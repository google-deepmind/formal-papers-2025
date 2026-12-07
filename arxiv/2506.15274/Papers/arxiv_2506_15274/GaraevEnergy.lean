module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmoy Bera, E. Malavika, "Metric
   Poissonian pair correlation and additive energy", arXiv:2506.15274 (v2),
   https://arxiv.org/abs/2506.15274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15274.Defs

import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Garaev's Additive Energy Bound for `⌊n (log n)^K⌋`

Formalizes Garaev's additive energy bound for $a_n = \lfloor n (\log n)^K \rfloor$ ($K \ge 1$,
Garaev 2005, Cor. 2; `MPPC_and_additive_energy.tex`, lines 160–163) under standard Lean axioms.

## Main declarations & source correspondence
- `garaevSeq`, `garaevSeq_def`, `garaevSeqShifted`, `garaevSeqShifted_def`, `garaevSeqShifted_eq`,
  `garaevSeq_strictMonoOn`, `garaevSeqShifted_strictMono` (Section 1).
- `garaev_cor2_addEnergy_le`, `garaev_cor2_addEnergy_shifted_le`:
  $E[A_N] \le C_G N^3 / (\log N)^{K - 1}$ for $K \ge 1$, $N \ge 2$ (`MPPC_and_additive_energy.tex`).
-/

public section
open Filter MeasureTheory Set
open scoped BigOperators Combinatorics.Additive Topology

namespace Papers.arxiv_2506_15274

/-! ### 1. Sequence Definitions, Analytic Phase, and Strict Monotonicity -/

/-- Garaev's sequence $a_n = \lfloor n (\log n)^K \rfloor$ for real parameter `K`. -/
noncomputable def garaevSeq (K : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) * (Real.log (n : ℝ)) ^ K)

/-- Definitional expansion of `garaevSeq`. -/
theorem garaevSeq_def (K : ℝ) (n : ℕ) :
    garaevSeq K n = Nat.floor ((n : ℝ) * (Real.log (n : ℝ)) ^ K) := by rfl

/-- Shifted Garaev sequence $n \mapsto \lfloor (n + 2)(\log (n + 2))^K \rfloor$, which is
strictly increasing on all of `ℕ` for `K ≥ 1`. -/
noncomputable def garaevSeqShifted (K : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ K)

/-- Definitional expansion of `garaevSeqShifted`. -/
theorem garaevSeqShifted_def (K : ℝ) (n : ℕ) :
    garaevSeqShifted K n = Nat.floor (((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ K) := by
  rfl

/-- Compatibility `garaevSeqShifted K n = garaevSeq K (n + 2)`. -/
theorem garaevSeqShifted_eq (K : ℝ) (n : ℕ) : garaevSeqShifted K n = garaevSeq K (n + 2) := by rfl

private noncomputable def garaevPhase (K x : ℝ) : ℝ := x * (Real.log x) ^ K
private noncomputable def garaevPhaseDeriv (K x : ℝ) : ℝ :=
  (Real.log x) ^ K + K * (Real.log x) ^ (K - 1)
private noncomputable def garaevPhaseSecondDeriv (K x : ℝ) : ℝ :=
  x⁻¹ * (K * (Real.log x) ^ (K - 1) + K * (K - 1) * (Real.log x) ^ (K - 2))

private lemma log_three_gt_one : 1 < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    ((by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
private lemma garaevPhase_nonneg {K x : ℝ} (hx : 1 ≤ x) : 0 ≤ garaevPhase K x :=
  mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg hx) K)
private lemma garaevPhase_hasDerivAt {K x : ℝ} (hx : 1 < x) :
    HasDerivAt (garaevPhase K) (garaevPhaseDeriv K x) x :=
  ((hasDerivAt_id x).mul ((Real.hasDerivAt_log (by linarith)).rpow_const (p := K)
    (Or.inl (Real.log_pos hx).ne'))).congr_deriv
    (by dsimp [garaevPhaseDeriv]; field_simp [(by linarith : x ≠ 0)])
private lemma garaevPhaseDeriv_hasDerivAt {K x : ℝ} (hx : 1 < x) :
    HasDerivAt (garaevPhaseDeriv K) (garaevPhaseSecondDeriv K x) x :=
  (((Real.hasDerivAt_log (by linarith)).rpow_const (p := K) (Or.inl (Real.log_pos hx).ne')).add
    (((Real.hasDerivAt_log (by linarith)).rpow_const (p := K - 1)
      (Or.inl (Real.log_pos hx).ne')).const_mul K)).congr_deriv
    (by dsimp [garaevPhaseSecondDeriv]; rw [show K - 1 - 1 = K - 2 by ring]; ring)
private lemma garaevPhaseSecondDeriv_pos {K x : ℝ} (hK : 1 ≤ K) (hx : 1 < x) :
    0 < garaevPhaseSecondDeriv K x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  exact mul_pos (inv_pos.mpr (by linarith)) (add_pos_of_pos_of_nonneg
    (mul_pos (by linarith) (Real.rpow_pos_of_pos hlog _)) (by positivity))
private lemma garaevPhaseDeriv_strictMonoOn {K : ℝ} (hK : 1 ≤ K) :
    StrictMonoOn (garaevPhaseDeriv K) (Set.Ioi 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun _ hx ↦ (garaevPhaseDeriv_hasDerivAt hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ by rw [interior_Ioi] at hx; rw [(garaevPhaseDeriv_hasDerivAt hx).deriv]
                   exact garaevPhaseSecondDeriv_pos hK hx)
private lemma exists_garaevPhase_diff_eq (K : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ ξ ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      garaevPhase K ((n + 1 : ℕ) : ℝ) - garaevPhase K (n : ℝ) = garaevPhaseDeriv K ξ := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (garaevPhase K) (garaevPhaseDeriv K)
    (by exact_mod_cast (by omega : n < n + 1) : (n : ℝ) < ((n + 1 : ℕ) : ℝ))
    (fun _ hz ↦ (garaevPhase_hasDerivAt (lt_of_lt_of_le hn1 hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz ↦ garaevPhase_hasDerivAt (lt_of_lt_of_le hn1 hz.1.le))
  rw [show ((n + 1 : ℕ) : ℝ) - n = 1 by push_cast; ring, div_one] at hsl; exact ⟨ξ, hξ, hsl.symm⟩
private lemma two_lt_garaevPhaseDeriv {K x : ℝ} (hK : 1 ≤ K) (hx : 3 ≤ x) :
    2 < garaevPhaseDeriv K x := by
  have hlog3 : 1 < Real.log x := log_three_gt_one.trans_le (Real.log_le_log (by norm_num) hx)
  have hpowK : 1 < (Real.log x) ^ K := hlog3.trans_le
    (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog3.le hK)
  have hKmul : 1 ≤ K * (Real.log x) ^ (K - 1) :=
    one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hlog3.le (by linarith))
  dsimp [garaevPhaseDeriv]; linarith

private lemma two_mul_sub_lt_garaevPhase_sub {K x y : ℝ} (hK : 1 ≤ K) (hx : 3 ≤ x) (hxy : x < y) :
    2 * (y - x) < garaevPhase K y - garaevPhase K x := by
  have hx1 : 1 < x := by linarith
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (garaevPhase K) (garaevPhaseDeriv K) hxy
    (fun _ hz ↦ (garaevPhase_hasDerivAt (lt_of_lt_of_le hx1 hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz ↦ garaevPhase_hasDerivAt (lt_of_lt_of_le hx1 hz.1.le))
  have hgt := two_lt_garaevPhaseDeriv (x := ξ) hK (by linarith [hξ.1])
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at hsl; nlinarith

private lemma garaevSeq_add_two_le_succ {K : ℝ} (hK : 1 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    garaevSeq K n + 2 ≤ garaevSeq K (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hlt : (2 : ℝ) * (Real.log 2) ^ K < 2 := by
      have := Real.rpow_lt_one (Real.log_nonneg (by norm_num)) log_two_lt_one (by linarith)
      linarith
    have h2 : garaevSeq K 2 < 2 := by
      rw [garaevSeq_def, Nat.cast_ofNat]; exact (Nat.floor_lt (by positivity)).mpr hlt
    have h3 : 3 ≤ garaevSeq K 3 := by
      have := Real.one_le_rpow log_three_gt_one.le (by linarith : 0 ≤ K)
      rw [garaevSeq_def, Nat.cast_ofNat]; exact Nat.le_floor (by push_cast; linarith)
    rw [show (2 : ℕ) + 1 = 3 by decide]; omega
  · have hdiff := two_mul_sub_lt_garaevPhase_sub hK (by exact_mod_cast (by omega : 3 ≤ n))
      (by exact_mod_cast (by omega : n < n + 1) : (n : ℝ) < ((n + 1 : ℕ) : ℝ))
    rw [Nat.cast_add, Nat.cast_one] at hdiff
    have hfl : (garaevSeq K n : ℝ) ≤ garaevPhase K n := by
      rw [garaevSeq_def]
      exact Nat.floor_le (garaevPhase_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    rw [garaevSeq_def] at hfl ⊢; dsimp [garaevPhase] at hdiff hfl
    exact Nat.le_floor (by push_cast; linarith)

/-- For `K ≥ 1`, `garaevSeq K` is strictly monotone on `{n : ℕ | 2 ≤ n}`. -/
theorem garaevSeq_strictMonoOn {K : ℝ} (hK : 1 ≤ K) : StrictMonoOn (garaevSeq K) (Set.Ici 2) := by
  intro a ha b _ hab; rw [Set.mem_Ici] at ha; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hstep : ∀ k : ℕ, garaevSeq K a < garaevSeq K (a + k + 1) := fun k ↦ by
    induction k with
    | zero => have h2 := garaevSeq_add_two_le_succ hK ha; rw [add_zero]; omega
    | succ r ih =>
      have h2 := garaevSeq_add_two_le_succ hK (show 2 ≤ a + r + 1 by omega)
      rw [show a + (r + 1) + 1 = (a + r + 1) + 1 by omega]; omega
  simpa [Nat.add_assoc] using hstep d

/-- For `K ≥ 1`, the shifted sequence `garaevSeqShifted K` is strictly monotone on all of `ℕ`. -/
theorem garaevSeqShifted_strictMono {K : ℝ} (hK : 1 ≤ K) : StrictMono (garaevSeqShifted K) :=
  fun a b hab ↦ garaevSeq_strictMonoOn hK (by simp : (2 : ℕ) ≤ a + 2)
    (by simp : (2 : ℕ) ≤ b + 2) (by omega)

/-! ### 2. Fejér Kernel Weight and Moment Identities -/

private noncomputable def fejerWeight (u : ℝ) : ℝ :=
  ∫ t in (-1 / 4 : ℝ)..(1 / 4), (1 - 4 * |t|) * Real.cos (2 * Real.pi * t * u)

private lemma integral_even_symm {f : ℝ → ℝ} (hf : Continuous f) (heven : ∀ t, f (-t) = f t)
    (a : ℝ) : ∫ t in (-a)..a, f t = 2 * ∫ t in (0 : ℝ)..a, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-a) 0)
    (hf.intervalIntegrable 0 a)]
  have hc := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := a)
  simp_rw [heven, neg_zero] at hc; rw [hc.symm]; ring

private lemma fejerWeight_eq_two_integral (u : ℝ) :
    fejerWeight u = 2 * ∫ t in (0 : ℝ)..(1 / 4), (1 - 4 * t) * Real.cos (2 * Real.pi * t * u) := by
  dsimp [fejerWeight]; rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring,
    integral_even_symm (by fun_prop) (fun t ↦ by simp [abs_neg, Real.cos_neg]) (1 / 4)]
  congr 1; exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4), Set.mem_Icc] at ht; rw [abs_of_nonneg ht.1]

private lemma fejerWeight_zero : fejerWeight 0 = 1 / 4 := by
  rw [fejerWeight_eq_two_integral]; simp only [mul_zero, Real.cos_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t ↦ 1 - 4 * t)
    (fun t _ ↦ ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).const_mul 2)).congr_deriv (by ring))
    ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 4 * x).intervalIntegrable 0 (1 / 4))]; norm_num

private lemma fejerWeight_ne_zero {u : ℝ} (hu : u ≠ 0) :
    fejerWeight u = 4 * (Real.sin (Real.pi * u / 4) / (Real.pi * u)) ^ 2 := by
  rw [fejerWeight_eq_two_integral]
  have h2pi_u : 2 * Real.pi * u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu
  let F : ℝ → ℝ := fun t ↦ ((1 - 4 * t) * Real.sin (2 * Real.pi * t * u)) / (2 * Real.pi * u) -
    4 * Real.cos (2 * Real.pi * t * u) / (2 * Real.pi * u) ^ 2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1 / 4) (f := F)
    (fun t _ ↦ by
      have hl := ((hasDerivAt_id t).const_mul (2 * Real.pi)).mul_const u
      exact ((((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_id t).const_mul 4)).mul hl.sin).div_const (2 * Real.pi * u) |>.sub
        ((hl.cos.const_mul 4).div_const ((2 * Real.pi * u) ^ 2))).congr_deriv
        (by dsimp; field_simp [h2pi_u]; ring))
    ((by fun_prop : Continuous fun x : ℝ ↦
      (1 - 4 * x) * Real.cos (2 * Real.pi * x * u)).intervalIntegrable 0 (1 / 4))
  have hcos_half : 1 - Real.cos (Real.pi * u / 2) = 2 * (Real.sin (Real.pi * u / 4)) ^ 2 := by
    have h := Real.cos_two_mul' (Real.pi * u / 4)
    rw [show 2 * (Real.pi * u / 4) = Real.pi * u / 2 by ring] at h
    linarith [Real.cos_sq_add_sin_sq (Real.pi * u / 4)]
  have hF_eval : F (1 / 4) - F 0 = (1 - Real.cos (Real.pi * u / 2)) / (Real.pi * u) ^ 2 := by
    dsimp [F]; rw [show 2 * Real.pi * (1 / 4 : ℝ) * u = Real.pi * u / 2 by ring,
      show 2 * Real.pi * (0 : ℝ) * u = 0 by ring, Real.sin_zero, Real.cos_zero]
    field_simp [Real.pi_ne_zero, hu]; ring
  rw [hint, hF_eval, hcos_half]; field_simp [Real.pi_ne_zero, hu]; ring

private lemma fejerWeight_nonneg (u : ℝ) : 0 ≤ fejerWeight u := by
  by_cases hu : u = 0
  · subst hu; rw [fejerWeight_zero]; norm_num
  · rw [fejerWeight_ne_zero hu]; positivity

private lemma inv_pi_sq_le_fejerWeight {u : ℝ} (hu : |u| ≤ 2) :
    1 / Real.pi ^ 2 ≤ fejerWeight u := by
  by_cases hu0 : u = 0
  · subst hu0; rw [fejerWeight_zero]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [Real.pi_gt_three])
  · rw [fejerWeight_ne_zero hu0]
    have hle_pi : Real.pi * |u| / 4 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin_sq : (Real.sin (Real.pi * |u| / 4)) ^ 2 = (Real.sin (Real.pi * u / 4)) ^ 2 := by
      rcases le_total 0 u with h | h <;> [rw [abs_of_nonneg h];
        rw [abs_of_nonpos h, mul_neg, neg_div, Real.sin_neg, neg_sq]]
    have hsin_ge : |u| / 2 ≤ Real.sin (Real.pi * |u| / 4) :=
      (by field_simp [Real.pi_ne_zero]; ring : |u| / 2 = 2 / Real.pi * (Real.pi * |u| / 4)).trans_le
        (Real.mul_le_sin (by positivity) hle_pi)
    have hdiv : 1 / (2 * Real.pi) ≤ Real.sin (Real.pi * |u| / 4) / (Real.pi * |u|) := by
      rw [div_le_div_iff₀ (by positivity) (mul_pos Real.pi_pos (abs_pos.mpr hu0))]
      nlinarith [Real.pi_pos]
    have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
    rw [div_pow, div_pow, hsin_sq, mul_pow, mul_pow, sq_abs] at hsq; rw [div_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq' (by
      field_simp [Real.pi_ne_zero]; ring)

private lemma fejerWeight_le_inv_sq {u : ℝ} (hu : u ≠ 0) : fejerWeight u ≤ 1 / u ^ 2 := by
  rw [fejerWeight_ne_zero hu, div_pow]
  have hsin := Real.sin_sq_le_one (Real.pi * u / 4)
  have hpi : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  exact ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsin (by positivity))
    (by norm_num) : 4 * ((Real.sin (Real.pi * u / 4)) ^ 2 / (Real.pi * u) ^ 2) ≤
      4 * (1 / (Real.pi * u) ^ 2))).trans (by
    rw [show 4 * (1 / (Real.pi * u) ^ 2) = 4 / (Real.pi ^ 2 * u ^ 2) by ring,
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) hu2_pos) hu2_pos]
    nlinarith [sq_nonneg u])

private lemma stdExp_sum_mul_conj (S : Finset ℕ) (y : ℕ → ℝ) (t : ℝ) :
    (∑ n ∈ S, CircleMethod.stdExp (t * y n)) *
        star (∑ n ∈ S, CircleMethod.stdExp (t * y n)) =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, CircleMethod.stdExp (t * (y n₁ - y n₂)) := by
  rw [(star_sum ..).trans (Finset.sum_congr rfl fun n _ ↦ CircleMethod.star_stdExp _),
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← CircleMethod.stdExp_add]; congr 1; ring

private lemma stdExp_re_eq_cos (α : ℝ) :
    (CircleMethod.stdExp α).re = Real.cos (2 * Real.pi * α) := by
  rw [CircleMethod.stdExp_def, show (2 * Real.pi * Complex.I * (α : ℝ) : ℂ) =
    ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

private lemma integral_fejer_sum_cos {α : Type*} (T : Finset α) (c : α → ℝ) :
    ∫ t in (-1 / 4 : ℝ)..(1 / 4), ∑ x ∈ T, (1 - 4 * |t|) * Real.cos (2 * Real.pi * t * c x) =
      ∑ x ∈ T, fejerWeight (c x) :=
  (intervalIntegral.integral_finsetSum fun x _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
    (1 - 4 * |t|) * Real.cos (2 * Real.pi * t * c x)).intervalIntegrable _ _).trans
    (Finset.sum_congr rfl fun _ _ ↦ rfl)

private lemma integral_fejer_norm_sum_sq (S : Finset ℕ) (y : ℕ → ℝ) :
    ∫ t in (-1 / 4 : ℝ)..(1 / 4),
        (1 - 4 * |t|) * ‖∑ n ∈ S, CircleMethod.stdExp (t * y n)‖ ^ 2 =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, fejerWeight (y n₁ - y n₂) := by
  have heq : ∀ t : ℝ, (1 - 4 * |t|) * ‖∑ n ∈ S, CircleMethod.stdExp (t * y n)‖ ^ 2 =
      ∑ p ∈ S ×ˢ S, (1 - 4 * |t|) * Real.cos (2 * Real.pi * t * (y p.1 - y p.2)) := by
    intro t; set z := ∑ n ∈ S, CircleMethod.stdExp (t * y n)
    have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [show ‖z‖ ^ 2 = ∑ n₁ ∈ S, ∑ n₂ ∈ S, Real.cos (2 * Real.pi * t * (y n₁ - y n₂)) by
      rw [show ‖z‖ ^ 2 = (z * star z).re by rw [hmul, Complex.ofReal_re],
        stdExp_sum_mul_conj S y t]; simp only [Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [stdExp_re_eq_cos]; ring_nf, Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  simp_rw [heq]; rw [integral_fejer_sum_cos, Finset.sum_product]

private lemma integral_fejer_norm_sum_pow_four (S : Finset ℕ) (y : ℕ → ℝ) :
    ∫ t in (-1 / 4 : ℝ)..(1 / 4),
        (1 - 4 * |t|) * ‖∑ n ∈ S, CircleMethod.stdExp (t * y n)‖ ^ 4 =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S, fejerWeight (y n₁ + y n₂ - y n₃ - y n₄) := by
  have heq : ∀ t : ℝ, (1 - 4 * |t|) * ‖∑ n ∈ S, CircleMethod.stdExp (t * y n)‖ ^ 4 =
      ∑ q ∈ (S ×ˢ S) ×ˢ S ×ˢ S,
        (1 - 4 * |t|) * Real.cos (2 * Real.pi * t * (y q.1.1 + y q.1.2 - y q.2.1 - y q.2.2)) := by
    intro t; set z := ∑ n ∈ S, CircleMethod.stdExp (t * y n)
    have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hre : ‖z‖ ^ 4 = ((z * star z) * (z * star z)).re := by
      rw [show (‖z‖ ^ 4 : ℝ) = (‖z‖ ^ 2) ^ 2 by ring, hmul, ← Complex.ofReal_mul,
        Complex.ofReal_re, sq]
    have hexp : (z * star z) * (z * star z) = ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
        CircleMethod.stdExp (t * (y n₁ + y n₂ - y n₃ - y n₄)) := by
      rw [stdExp_sum_mul_conj S y t, Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, ← CircleMethod.stdExp_add]
      refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_congr rfl fun n₃ _ ↦
          Finset.sum_congr rfl fun n₄ _ ↦ by congr 2; ring)
    rw [show ‖z‖ ^ 4 = ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
        Real.cos (2 * Real.pi * t * (y n₁ + y n₂ - y n₃ - y n₄)) by
      rw [hre, hexp]; simp only [Complex.re_sum, stdExp_re_eq_cos]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf]
    simp_rw [Finset.sum_product, Finset.mul_sum]
  simp_rw [heq]; rw [integral_fejer_sum_cos]; simp_rw [Finset.sum_product]

private lemma sum_Icc_inv_sq_le_two (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := fun n hn ↦ by
      induction n with
      | zero => omega
      | succ k ihk =>
        rcases eq_or_lt_of_le hn with h0 | hk
        · have : k = 0 := by omega
          subst this; norm_num
        · rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp)]
          have hinv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
            rw [show (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
              1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by field_simp; push_cast; ring]
            exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
          linarith [ihk (by omega)]
    linarith [htele M (Nat.pos_of_ne_zero hM), show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]

private lemma sum_fejer_branch_le_half {K : ℝ} (hK : 1 ≤ K) {M : ℕ} {T : Finset ℕ}
    (φ : ℕ → ℕ) (n₁ : ℕ) (hn₁ : 3 ≤ n₁)
    (hT : ∀ n₂ ∈ T, 3 ≤ n₂ ∧ n₂ ≠ n₁ ∧ 1 ≤ φ n₂ ∧ φ n₂ ≤ M ∧
      ((φ n₂ : ℝ) = |(n₁ : ℝ) - (n₂ : ℝ)|))
    (hinj : ∀ a ∈ T, ∀ b ∈ T, φ a = φ b → a = b) :
    ∑ n₂ ∈ T, fejerWeight (garaevPhase K n₁ - garaevPhase K n₂) ≤ 1 / 2 := by
  have hterm : ∀ n₂ ∈ T,
      fejerWeight (garaevPhase K n₁ - garaevPhase K n₂) ≤ (1 / 4 : ℝ) * (1 / (φ n₂ : ℝ) ^ 2) := by
    intro n₂ hn₂; obtain ⟨hn₂3, hne, hφ1, _, hφeq⟩ := hT n₂ hn₂
    have h2 : 2 * (φ n₂ : ℝ) < |garaevPhase K n₁ - garaevPhase K n₂| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hltR : (n₂ : ℝ) < (n₁ : ℝ) := by exact_mod_cast hlt
        have hsub := two_mul_sub_lt_garaevPhase_sub hK (by exact_mod_cast hn₂3) hltR
        rw [abs_of_pos (by linarith)]; rw [abs_of_nonneg (by linarith)] at hφeq; linarith
      · have hgtR : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast hgt
        have hsub := two_mul_sub_lt_garaevPhase_sub hK (by exact_mod_cast hn₁) hgtR
        rw [abs_of_neg (by linarith), neg_sub]; rw [abs_of_nonpos (by linarith)] at hφeq; linarith
    have hne_p : garaevPhase K n₁ - garaevPhase K n₂ ≠ 0 := fun hz ↦ by
      rw [hz, abs_zero] at h2; linarith [show (1 : ℝ) ≤ (φ n₂ : ℝ) by exact_mod_cast hφ1]
    have hφ_pos : (0 : ℝ) < (φ n₂ : ℝ) := by exact_mod_cast (by omega : 0 < φ n₂)
    have hsq : 4 * (φ n₂ : ℝ) ^ 2 ≤ (garaevPhase K n₁ - garaevPhase K n₂) ^ 2 := by
      have := sq_abs (garaevPhase K n₁ - garaevPhase K n₂); nlinarith
    exact (fejerWeight_le_inv_sq hne_p).trans ((one_div_le_one_div_of_le (by positivity)
      hsq).trans_eq (by ring))
  calc ∑ n₂ ∈ T, fejerWeight (garaevPhase K n₁ - garaevPhase K n₂)
      ≤ (1 / 4 : ℝ) * ∑ d ∈ T.image φ, 1 / (d : ℝ) ^ 2 :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, Finset.sum_image hinj])
    _ ≤ (1 / 4 : ℝ) * ∑ d ∈ Finset.Icc 1 M, 1 / (d : ℝ) ^ 2 := by
        gcongr; intro d hd; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_Icc.mpr ⟨(hT a ha).2.2.1, (hT a ha).2.2.2.1⟩
    _ ≤ (1 / 4 : ℝ) * 2 := by gcongr; exact sum_Icc_inv_sq_le_two M
    _ = 1 / 2 := by norm_num

private lemma integral_fejer_norm_sum_sq_le {K : ℝ} (hK : 1 ≤ K) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 3 ≤ n) :
    ∫ t in (-1 / 4 : ℝ)..(1 / 4),
        (1 - 4 * |t|) * ‖∑ n ∈ S, CircleMethod.stdExp (t * garaevPhase K n)‖ ^ 2 ≤
      2 * (S.card : ℝ) := by
  rw [integral_fejer_norm_sum_sq]
  have hrow : ∀ n₁ ∈ S, ∑ n₂ ∈ S, fejerWeight (garaevPhase K n₁ - garaevPhase K n₂) ≤ 2 := by
    intro n₁ hn₁; set M : ℕ := S.sup (fun x ↦ x)
    have hsplit : S = insert n₁ (S.filter (· > n₁) ∪ S.filter (· < n₁)) := by
      ext n₂; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro h; rcases lt_trichotomy n₂ n₁ with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨h, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h, hgt⟩)
      · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_filter]; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; omega)]
    have h0 : fejerWeight (garaevPhase K n₁ - garaevPhase K n₁) = 1 / 4 := by
      rw [sub_self, fejerWeight_zero]
    have hupper := sum_fejer_branch_le_half hK (· - n₁) n₁ (hS n₁ hn₁) (T := S.filter (· > n₁))
      (M := M) (fun n₂ hn₂ ↦ by
        simp only [Finset.mem_filter] at hn₂; have := Finset.le_sup (f := fun x ↦ x) hn₂.1
        exact ⟨hS n₂ hn₂.1, by omega, by omega, by omega, by
          rw [abs_of_nonpos (by linarith [show (n₁ : ℝ) < (n₂ : ℝ) by exact_mod_cast hn₂.2]),
            neg_sub, Nat.cast_sub hn₂.2.le]⟩)
      (fun a ha b hb hab ↦ by simp only [Finset.mem_filter] at ha hb; omega)
    have hlower := sum_fejer_branch_le_half hK (n₁ - ·) n₁ (hS n₁ hn₁) (T := S.filter (· < n₁))
      (M := M) (fun n₂ hn₂ ↦ by
        simp only [Finset.mem_filter] at hn₂; have := Finset.le_sup (f := fun x ↦ x) hn₁
        exact ⟨hS n₂ hn₂.1, by omega, by omega, by omega, by
          rw [abs_of_nonneg (by linarith [show (n₂ : ℝ) < (n₁ : ℝ) by exact_mod_cast hn₂.2]),
            Nat.cast_sub hn₂.2.le]⟩)
      (fun a ha b hb hab ↦ by simp only [Finset.mem_filter] at ha hb; omega)
    linarith
  exact (Finset.sum_le_sum hrow).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])

/-! ### 3. Second-Derivative Kusmin–Landau Bound -/

private lemma norm_sum_stdExp_inc_second_deriv {M N : ℕ} {φ Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam2 : 0 < lam2) (hU2_lt : U2 < Real.sqrt lam2)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1), Δ (n + 1) - Δ n ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (φ n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  set θ : ℝ := min (1 / 4) (Real.sqrt lam2 / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_quarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_half : θ ≤ 1 / 2 := hθ_quarter.trans (by norm_num)
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam2 := by
    linarith [min_le_right (1 / 4) (Real.sqrt lam2 / 2)]
  have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam2 := by
    rcases le_total (1 / 4) (Real.sqrt lam2 / 2) with h | h
    · dsimp [θ]; rw [min_eq_left h]; linarith [show (0 : ℝ) ≤ 2 / Real.sqrt lam2 by positivity]
    · dsimp [θ]; rw [min_eq_right h, show 1 / (Real.sqrt lam2 / 2) = 2 / Real.sqrt lam2 by
        field_simp [hsqrt_pos.ne']]; linarith
  have hmono_diff : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
      Δ n₁ + (d : ℝ) * lam2 ≤ Δ (n₁ + d) ∧ Δ (n₁ + d) ≤ Δ n₁ + (d : ℝ) * U2 := fun d ↦ by
    induction d with
    | zero => intro _ _ _; simp
    | succ r ih =>
      intro n₁ hn₁ hn₂; obtain ⟨ih1, ih2⟩ := ih n₁ hn₁ (by omega)
      have hm : n₁ + r ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [← Nat.add_assoc]; push_cast
      exact ⟨by linarith [hstep_lo _ hm], by linarith [hstep_hi _ hm]⟩
  have hmono_pair : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N, n₁ ≤ n₂ →
      Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧ Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := by
    intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_sub_cancel_left] using hmono_diff d n₁ hn₁.1 hn₂.2
  have hlam2_le_U2 : lam2 ≤ U2 := by
    have hm : M + 1 ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    linarith [hstep_lo _ hm, hstep_hi _ hm]
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2 := (one_le_div hsqrt_pos).mpr <| by
    have hlt : Real.sqrt lam2 * Real.sqrt lam2 < 1 * Real.sqrt lam2 := by
      rw [Real.mul_self_sqrt hlam2.le, one_mul]; exact hlam2_le_U2.trans_lt hU2_lt
    exact (lt_of_mul_lt_mul_right hlt hsqrt_pos.le).le
  set k₀ : ℤ := ⌊Δ (M + 1)⌋; set k₁ : ℤ := ⌊Δ (N - 1)⌋ + 1
  have hk_range : ∀ n ∈ Finset.Ico (M + 1) N, (k₀ : ℝ) ≤ Δ n ∧ Δ n ≤ (k₁ : ℝ) := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have h1 := (hmono_pair (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) n
      (Finset.mem_Ico.mpr hn) hn.1).1
    have h2 := (hmono_pair n (Finset.mem_Ico.mpr hn) (N - 1)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega)).1
    have : (0 : ℝ) ≤ ((n - (M + 1) : ℕ) : ℝ) * lam2 := by positivity
    have : (0 : ℝ) ≤ ((N - 1 - n : ℕ) : ℝ) * lam2 := by positivity
    exact ⟨(Int.floor_le _).trans (by linarith), (by linarith : Δ n ≤ Δ (N - 1)).trans
      (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (N - 1))])⟩
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    have h := hk_range (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩); exact_mod_cast h.1.trans h.2
  have hk_span : ((k₁ - k₀ : ℤ) : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 2 := by
    have hdiff := (hmono_pair (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (N - 1)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega)).2
    have hlen : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
      exact_mod_cast (show N - 1 - (M + 1) ≤ N - M by omega)
    have hk0_gt := Int.sub_one_lt_floor (Δ (M + 1))
    have hk1_le : (k₁ : ℝ) ≤ Δ (N - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (N - 1))]
    push_cast; nlinarith [lt_of_lt_of_le hlam2 hlam2_le_U2]
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hdisj_BG : ∀ k₁' k₂' : ℤ, Disjoint (Bset k₁') (Gopen k₂') := fun k₁' k₂' ↦
    Finset.disjoint_left.mpr fun n hB hG ↦ by
      simp only [Bset, Gopen, Finset.mem_filter] at hB hG
      rcases lt_or_ge k₁' (k₂' + 1) with h | h
      · have : (k₁' : ℝ) ≤ (k₂' : ℝ) := by exact_mod_cast Int.le_of_lt_add_one h
        linarith [hB.2.2, hG.2.1]
      · have : (k₂' : ℝ) + 1 ≤ (k₁' : ℝ) := by exact_mod_cast h
        linarith [hB.2.1, hG.2.2]
  have hdisj_B : (Ks : Set ℤ).PairwiseDisjoint Bset := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun n ha hb ↦ by
      simp only [Bset, Finset.mem_filter] at ha hb
      have hor : (a : ℝ) + 1 ≤ b ∨ (b : ℝ) + 1 ≤ a := by
        rcases lt_or_gt_of_ne hab with h | h <;> [left; right] <;> exact_mod_cast h
      rcases hor with h | h <;> linarith [ha.2, hb.2, hθ_quarter]
  have hdisj_G : (Ks : Set ℤ).PairwiseDisjoint Gopen := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun n ha hb ↦ by
      simp only [Gopen, Finset.mem_filter] at ha hb
      have hor : (a : ℝ) + 1 ≤ b ∨ (b : ℝ) + 1 ≤ a := by
        rcases lt_or_gt_of_ne hab with h | h <;> [left; right] <;> exact_mod_cast h
      rcases hor with h | h <;> linarith [ha.2, hb.2, hθ_pos]
  have hpart : Finset.Ico (M + 1) N = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
    ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter,
      Ks, Finset.mem_Icc]
    refine ⟨fun hn ↦ ?_, by rintro (⟨_, _, hn, _⟩ | ⟨_, _, hn, _⟩) <;> exact hn⟩
    obtain ⟨hlo, hhi⟩ := hk_range n hn; set m : ℤ := ⌊Δ n⌋
    have hm_le := Int.floor_le (Δ n); have hm_gt := Int.lt_floor_add_one (Δ n)
    have hm_k₀ : k₀ ≤ m := by
      by_contra! h; have : (m : ℝ) + 1 ≤ k₀ := by exact_mod_cast h
      linarith
    have hm_k₁ : m ≤ k₁ := Int.floor_le_iff.mpr (by linarith)
    by_cases hL : Δ n ≤ (m : ℝ) + θ
    · exact Or.inl ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, hL⟩⟩
    · by_cases hR : (m : ℝ) + 1 - θ ≤ Δ n
      · have hm1 : m + 1 ≤ k₁ := by
          by_contra! h; have : (m : ℝ) + 1 ≥ (k₁ : ℝ) + 1 := by exact_mod_cast h
          linarith
        exact Or.inl ⟨m + 1, ⟨by omega, hm1⟩, hn, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · exact Or.inr ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, by linarith⟩⟩
  have hB_card : ∀ k ∈ Ks, ((Bset k).card : ℝ) ≤ 2 * θ / lam2 + 1 := fun k _ ↦ by
    by_cases hne : (Bset k).Nonempty
    · set u := (Bset k).min' hne; set v := (Bset k).max' hne
      have hu_mem := Finset.min'_mem (Bset k) hne; have hv_mem := Finset.max'_mem (Bset k) hne
      have huv : u ≤ v := Finset.min'_le (Bset k) v hv_mem
      have h1 : (Bset k).card ≤ v + 1 - u := (Finset.card_le_card fun n hn ↦ Finset.mem_Icc.mpr
        ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩).trans_eq (Nat.card_Icc u v)
      have hcard_le : ((Bset k).card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
        exact_mod_cast (h1.trans_eq (by omega) : (Bset k).card ≤ (v - u) + 1)
      simp only [Bset, Finset.mem_filter] at hu_mem hv_mem
      have hstep := (hmono_pair u hu_mem.1 v hv_mem.1 huv).1
      have hdiv : ((v - u : ℕ) : ℝ) ≤ 2 * θ / lam2 :=
        (le_div_iff₀ hlam2).mpr (by linarith [hu_mem.2.1, hv_mem.2.2])
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hG_sum : ∀ k ∈ Ks, ‖∑ n ∈ Gopen k, CircleMethod.stdExp (φ n)‖ ≤ 1 + 1 / θ := fun k _ ↦ by
    have hmΔ : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
      have := (hmono_pair n₁ hn₁ n₂ hn₂ hle).1
      have : (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 := by positivity
      linarith
    by_cases hne : (Gopen k).Nonempty
    · let u₀ := (Gopen k).min' hne; let v := (Gopen k).max' hne
      have hu₀ := Finset.min'_mem (Gopen k) hne; have hv := Finset.max'_mem (Gopen k) hne
      have huI := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀).1
      have hvI := Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1
      have hG_eq : Gopen k = Finset.Ioc (u₀ - 1) v := by
        ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
          ⟨by have := Finset.min'_le (Gopen k) n hn; omega, Finset.le_max' (Gopen k) n hn⟩,
          fun hn ↦ ?_⟩
        rw [Finset.mem_Ioc] at hn
        have hnI : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨hnI, lt_of_lt_of_le (Finset.mem_filter.mp hu₀).2.1
          (hmΔ _ (Finset.mem_Ico.mpr huI) n hnI (by omega)),
          lt_of_le_of_lt (hmΔ n hnI _ (Finset.mem_Ico.mpr hvI) hn.2) (Finset.mem_filter.mp hv).2.2⟩
      rw [hG_eq]; refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half
        (fun n hn ↦ ?_) (Or.inl fun n₁ hn₁ n₂ hn₂ hle ↦ ?_)
      · rw [Finset.mem_Ico] at hn
        have hb := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : n ∈ Gopen k)).2
        rw [← hΔ_def n]; exact ⟨hb.1.le, hb.2.le⟩
      · rw [Finset.mem_Ico] at hn₁ hn₂; rw [← hΔ_def n₁, ← hΔ_def n₂]
        exact hmΔ n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  rw [show Finset.Ioc M N = insert N (Finset.Ico (M + 1) N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  have hdisj_u : Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) := by
    rw [Finset.disjoint_biUnion_left]; intro k₁' _
    rw [Finset.disjoint_biUnion_right]; exact fun k₂' _ ↦ hdisj_BG k₁' k₂'
  rw [hpart, Finset.sum_union hdisj_u, Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
  have h2θ_lam : 2 * θ / lam2 ≤ 1 / Real.sqrt lam2 := by
    rw [div_le_div_iff₀ hlam2 hsqrt_pos, one_mul, show 2 * θ * Real.sqrt lam2 ≤ lam2 ↔
      2 * θ * Real.sqrt lam2 ≤ Real.sqrt lam2 * Real.sqrt lam2 by rw [Real.mul_self_sqrt hlam2.le]]
    exact mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le
  have hB_norm : ‖∑ k ∈ Ks, ∑ n ∈ Bset k, CircleMethod.stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ((norm_sum_le _ _).trans_eq
      (by simp)).trans ((hB_card k hk).trans (add_le_add_left h2θ_lam 1)))).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hG_norm : ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, CircleMethod.stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦
      (hG_sum k hk).trans ((add_le_add_right hinv_θ_le 1).trans_eq
        (by ring : 1 + (4 + 2 / Real.sqrt lam2) = 5 + 2 / Real.sqrt lam2)))).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hKs_card : (Ks.card : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 3 := by
    have hce : (Ks.card : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc k₀ k₁]
      rw [(by exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega) :
        (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ))]; push_cast; ring
    linarith
  have h6_le : 6 ≤ 6 / Real.sqrt lam2 :=
    (le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt).trans_eq (by ring)
  have htri1 := norm_add_le (CircleMethod.stdExp (φ N))
    ((∑ k ∈ Ks, ∑ n ∈ Bset k, CircleMethod.stdExp (φ n)) +
      ∑ k ∈ Ks, ∑ n ∈ Gopen k, CircleMethod.stdExp (φ n))
  have htri2 := norm_add_le (∑ k ∈ Ks, ∑ n ∈ Bset k, CircleMethod.stdExp (φ n))
    (∑ k ∈ Ks, ∑ n ∈ Gopen k, CircleMethod.stdExp (φ n))
  rw [CircleMethod.norm_stdExp] at htri1
  have hsum_BG : (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) +
      (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) ≤ (Ks.card : ℝ) * (9 / Real.sqrt lam2) := by
    have h69 : 6 + 3 / Real.sqrt lam2 ≤ 9 / Real.sqrt lam2 := by
      linarith [(show 6 / Real.sqrt lam2 + 3 / Real.sqrt lam2 = 9 / Real.sqrt lam2 by ring)]
    exact (mul_le_mul_of_nonneg_left h69 (Nat.cast_nonneg Ks.card)).trans_eq' (by ring)
  linarith [hone_le_inv_sqrt, mul_le_mul_of_nonneg_right hKs_card
      (by positivity : 0 ≤ 9 / Real.sqrt lam2),
    (show 1 / Real.sqrt lam2 + 27 / Real.sqrt lam2 = 28 / Real.sqrt lam2 by ring),
    (show (((N - M : ℕ) : ℝ) * U2 + 3) * (9 / Real.sqrt lam2) =
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 by ring)]

private lemma norm_sum_Ioc_stdExp_le_second_deriv {M N : ℕ} {g g' g'' : ℝ → ℝ} {lam2 U2 : ℝ}
    (hMN : M ≤ N) (hlam2 : 0 < lam2)
    (hg_deriv : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt g (g' x) x)
    (hg'_deriv : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt g' (g'' x) x)
    (hd2 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), lam2 ≤ g'' x ∧ g'' x ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 + 2 := by
  have hU2 : 0 < U2 := by have hM := hd2 M ⟨le_rfl, by exact_mod_cast hMN⟩; linarith [hM.1, hM.2]
  have hsq : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  by_cases hshort : N ≤ M + 2
  · have hc : ((Finset.Ioc M N).card : ℝ) ≤ 2 := by
      rw [Nat.card_Ioc]; exact_mod_cast (by omega : N - M ≤ 2)
    have htriv := ((norm_sum_le (Finset.Ioc M N) (fun n ↦ CircleMethod.stdExp (g n))).trans_eq
      (by simp only [CircleMethod.norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one])).trans hc
    have : 0 ≤ 9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 := by positivity
    have : 0 ≤ 28 / Real.sqrt lam2 := by positivity
    linarith
  push Not at hshort
  by_cases hbig : Real.sqrt lam2 ≤ U2
  · have hc : ((Finset.Ioc M N).card : ℝ) = ((N - M : ℕ) : ℝ) := by rw [Nat.card_Ioc]
    have htriv := ((norm_sum_le (Finset.Ioc M N) (fun n ↦ CircleMethod.stdExp (g n))).trans_eq
      (by simp only [CircleMethod.norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one])).trans_eq
      hc
    have hmul : ((N - M : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) ((one_le_div hsq).mpr hbig)
    have : 0 ≤ ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 := by positivity
    have : 0 ≤ 28 / Real.sqrt lam2 := by positivity
    linarith [(show 9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 =
      9 * (((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2) by ring)]
  push Not at hbig
  have hstep : ∀ n ∈ Finset.Ico (M + 1) (N - 1),
      lam2 ≤ (g ((n + 2 : ℕ) : ℝ) - g ((n + 1 : ℕ) : ℝ)) -
        (g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) ∧
      (g ((n + 2 : ℕ) : ℝ) - g ((n + 1 : ℕ) : ℝ)) -
        (g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) ≤ U2 := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hMn : (M : ℝ) ≤ n := by exact_mod_cast (by omega : M ≤ n)
    have hn2N : ((n + 1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : n + 2 ≤ N)
    have hsub1 : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc hMn (by linarith)
    have hsub1p : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), t + 1 ∈ Set.Icc (M : ℝ) (N : ℝ) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨ξ, hξ, hs1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ g (x + 1) - g x)
      (fun t ↦ g' (t + 1) - g' t)
      (by exact_mod_cast (by omega : n < n + 1) : (n : ℝ) < ((n + 1 : ℕ) : ℝ))
      ((ContinuousOn.comp (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        (continuous_id.add continuous_const).continuousOn hsub1p).sub
        (fun t ht ↦ (hg_deriv t (hsub1 ht)).continuousAt.continuousWithinAt))
      (fun t ht ↦ ((hg_deriv (t + 1) (hsub1p t ⟨ht.1.le, ht.2.le⟩)).comp t
        ((hasDerivAt_id t).add_const 1) |>.sub
        (hg_deriv t (hsub1 ⟨ht.1.le, ht.2.le⟩))).congr_deriv (by ring))
    have hsub2 : Set.Icc ξ (ξ + 1) ⊆ Set.Icc (M : ℝ) (N : ℝ) := fun y hy ↦
      ⟨by linarith [hy.1, hξ.1], by linarith [hy.2, hξ.2]⟩
    obtain ⟨c, hc, hs2⟩ := exists_hasDerivAt_eq_slope g' g'' (by linarith : ξ < ξ + 1)
      (fun y hy ↦ (hg'_deriv y (hsub2 hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hg'_deriv y (hsub2 ⟨hy.1.le, hy.2.le⟩))
    rw [show ((n + 1 : ℕ) : ℝ) - n = 1 by push_cast; ring, div_one] at hs1
    rw [show ξ + 1 - ξ = 1 by ring, div_one] at hs2
    rw [show (g ((n + 2 : ℕ) : ℝ) - g ((n + 1 : ℕ) : ℝ)) - (g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) =
      g'' c by rw [show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at *; linarith]
    exact hd2 c (hsub2 ⟨hc.1.le, hc.2.le⟩)
  have hmain := norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ g n)
    (Δ := fun n ↦ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) hshort hlam2 hbig (fun _ ↦ rfl)
    (fun n hn ↦ by simpa [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) by ring_nf] using
      (hstep n hn).1)
    (fun n hn ↦ by simpa [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) by ring_nf] using
      (hstep n hn).2); linarith

/-! ### 4. Tail Exponential Sum Bounds on `[δ, δ₁]` and `[δ₁, 1/4]` -/

private noncomputable def garaevBlkConst (K : ℝ) : ℝ :=
  9 * K ^ 2 * (2 : ℝ) ^ K / Real.sqrt (K / 2 * (1 / 2 : ℝ) ^ K) +
    28 / Real.sqrt (K / 2 * (1 / 2 : ℝ) ^ K) * (2 : ℝ) ^ K + 2

private lemma garaevBlkConst_pos {K : ℝ} (hK : 1 < K) : 0 < garaevBlkConst K := by
  dsimp [garaevBlkConst]; positivity

private structure GaraevScale (K : ℝ) (M M₁ : ℕ) : Prop where
  hK : 1 < K
  hM100 : 100 ≤ M
  hlog_lin : 4 * K + 4 ≤ Real.log (M : ℝ)
  hlog_pow : max 2 (3 * garaevBlkConst K) * (Real.log (M : ℝ)) ^ (K + 1) ≤ (M : ℝ) ^ (1 / 2 : ℝ)
  hM₁_eq : M₁ = Nat.floor ((M : ℝ) / (Real.log (M : ℝ)) ^ K)

private lemma garaevScale_facts {K : ℝ} {M M₁ : ℕ} (hs : GaraevScale K M M₁) :
    1 < Real.log (M : ℝ) ∧ (10 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) ∧
      (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M₁ : ℝ) ∧ 10 ≤ M₁ ∧ M₁ < M ∧
      (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ Real.log (M₁ : ℝ) ∧
      2 * K ≤ Real.log (M₁ : ℝ) ∧ 4 * Real.log (M : ℝ) < (M : ℝ) := by
  have hK := hs.hK; have hlog1 : 1 < Real.log (M : ℝ) := by linarith [hs.hlog_lin]
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by have := hs.hM100; omega : 0 < M)
  have hten : (10 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hs.hM100 : (10 : ℝ) ^ 2 ≤ M)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (10 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at h; norm_num at h; exact h
  have h2pow : 2 * (Real.log (M : ℝ)) ^ K ≤ (M : ℝ) ^ (1 / 2 : ℝ) := (mul_le_mul
    (le_max_left 2 (3 * garaevBlkConst K)) (Real.rpow_le_rpow_of_exponent_le hlog1.le
      (by linarith : K ≤ K + 1)) (by positivity) (by positivity)).trans hs.hlog_pow
  have hpow_pos : 0 < (Real.log (M : ℝ)) ^ K := Real.rpow_pos_of_pos (by linarith) _
  have hM_eq : (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have hdiv_ge : 2 * (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ K := by
    rw [le_div_iff₀ hpow_pos, mul_comm 2, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2pow (by positivity)).trans_eq hM_eq.symm
  have hsqrt_M₁ : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M₁ : ℝ) := by
    have := Nat.sub_one_lt_floor ((M : ℝ) / (Real.log (M : ℝ)) ^ K); rw [← hs.hM₁_eq] at this
    linarith
  have hlog_le_pow : Real.log (M : ℝ) ≤ (Real.log (M : ℝ)) ^ K := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog1.le hK.le
  have hM₁_lt : M₁ < M := by
    have hfl : (M₁ : ℝ) ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ K := by
      rw [hs.hM₁_eq]; exact Nat.floor_le (by positivity)
    exact_mod_cast hfl.trans_lt (div_lt_self hM_pos (by linarith))
  have hlog_M₁ : (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ Real.log (M₁ : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hM_pos _) hsqrt_M₁
    rwa [Real.log_rpow hM_pos] at h
  exact ⟨hlog1, hten, hsqrt_M₁, by exact_mod_cast hten.trans hsqrt_M₁, hM₁_lt, hlog_M₁,
    by linarith [hs.hlog_lin], by nlinarith⟩

private lemma garaevScale_delta_lt_delta1 {K : ℝ} {M M₁ : ℕ} (hs : GaraevScale K M M₁) :
    1 / ((M : ℝ) * (Real.log (M : ℝ)) ^ (K - 1)) < 1 / (4 * (Real.log (M : ℝ)) ^ K) ∧
      1 / (4 * (Real.log (M : ℝ)) ^ K) < 1 / 4 := by
  obtain ⟨hlog1, _, _, _, _, _, _, h4log⟩ := garaevScale_facts hs; have hK := hs.hK
  have hpowK_gt : 1 < (Real.log (M : ℝ)) ^ K := hlog1.trans_le
    (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog1.le hK.le)
  have hpowK1_pos : 0 < (Real.log (M : ℝ)) ^ (K - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hpow_split : (Real.log (M : ℝ)) ^ K = Real.log (M : ℝ) * (Real.log (M : ℝ)) ^ (K - 1) := by
    conv_lhs => rw [show K = 1 + (K - 1) by ring, Real.rpow_add (by linarith), Real.rpow_one]
  exact ⟨one_div_lt_one_div_of_lt (by positivity)
      (by rw [hpow_split, ← mul_assoc]; exact mul_lt_mul_of_pos_right h4log hpowK1_pos),
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

private lemma garaevScale_tail_kusminLandau {K : ℝ} {M M₁ : ℕ} (hs : GaraevScale K M M₁)
    {t : ℝ} (ht_pos : 0 < t) (ht_hi : t ≤ 1 / (4 * (Real.log (M : ℝ)) ^ K)) :
    ‖∑ n ∈ Finset.Ioc M₁ M, CircleMethod.stdExp (t * garaevPhase K n)‖ ≤
      (2 * (2 : ℝ) ^ K) / (t * (Real.log (M : ℝ)) ^ K) := by
  have hK := hs.hK; obtain ⟨hlog1, _, _, hM₁_ge10, _, hlog_M₁, h2K_log, _⟩ := garaevScale_facts hs
  have hpowK_pos : 0 < (Real.log (M : ℝ)) ^ K := Real.rpow_pos_of_pos (by linarith) _
  set θ : ℝ := t * (1 / 2 : ℝ) ^ K * (Real.log (M : ℝ)) ^ K; have hθ_pos : 0 < θ := by positivity
  have hhalfK_le : (1 / 2 : ℝ) ^ K ≤ 1 / 2 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hK.le
  have ht1 : t * (Real.log (M : ℝ)) ^ K ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right ht_hi hpowK_pos.le).trans_eq (by field_simp [hpowK_pos.ne'])
  have hθ_quarter : θ ≤ 1 / 4 := by
    rw [show θ = (t * (Real.log (M : ℝ)) ^ K) * (1 / 2 : ℝ) ^ K by ring]
    exact (mul_le_mul ht1 hhalfK_le (by positivity) (by norm_num)).trans (by norm_num)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hrange : ∀ n ∈ Finset.Ico (M₁ + 1) M,
      (0 : ℤ) + θ ≤ t * garaevPhase K (n + 1 : ℕ) - t * garaevPhase K (n : ℝ) ∧
        t * garaevPhase K (n + 1 : ℕ) - t * garaevPhase K (n : ℝ) ≤ (0 : ℤ) + 1 - θ := by
    intro n hn; rw [Finset.mem_Ico] at hn
    obtain ⟨ξ, hξ, hslope⟩ := exists_garaevPhase_diff_eq K (by omega : 2 ≤ n)
    have hξ_ge : (M₁ : ℝ) ≤ ξ := by linarith [hξ.1, (by exact_mod_cast hn.1 : (M₁ + 1 : ℝ) ≤ n)]
    have hξ_le : ξ ≤ M := by linarith [hξ.2, (by exact_mod_cast hn.2 : ((n + 1 : ℕ) : ℝ) ≤ M)]
    have hlogξ_ge := hlog_M₁.trans (Real.log_le_log hM₁_pos hξ_ge)
    have hlogξ_le := Real.log_le_log (hM₁_pos.trans_le hξ_ge) hξ_le
    have hlogξ_2K := h2K_log.trans (Real.log_le_log hM₁_pos hξ_ge)
    have hlogξ_pos : 0 < Real.log ξ := by linarith
    have hderiv_lo : (1 / 2 : ℝ) ^ K * (Real.log (M : ℝ)) ^ K ≤ garaevPhaseDeriv K ξ := by
      have h1 := Real.rpow_le_rpow (by positivity) hlogξ_ge (by linarith : 0 ≤ K)
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
      have : 0 ≤ K * (Real.log ξ) ^ (K - 1) := by positivity
      dsimp [garaevPhaseDeriv]; linarith
    have hderiv_hi : garaevPhaseDeriv K ξ ≤ (3 / 2 : ℝ) * (Real.log (M : ℝ)) ^ K := by
      have hsplit : (Real.log ξ) ^ K = Real.log ξ * (Real.log ξ) ^ (K - 1) := by
        conv_lhs => rw [show K = 1 + (K - 1) by ring, Real.rpow_add hlogξ_pos, Real.rpow_one]
      have hK_le : K * (Real.log ξ) ^ (K - 1) ≤ (1 / 2 : ℝ) * (Real.log ξ) ^ K := by
        rw [hsplit, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hpow_le := Real.rpow_le_rpow hlogξ_pos.le hlogξ_le (by linarith : 0 ≤ K)
      dsimp [garaevPhaseDeriv]; linarith
    rw [show t * garaevPhase K ((n + 1 : ℕ) : ℝ) - t * garaevPhase K (n : ℝ) =
      t * garaevPhaseDeriv K ξ by rw [← mul_sub, hslope], Int.cast_zero, zero_add, zero_add]
    exact ⟨by have := mul_le_mul_of_nonneg_left hderiv_lo ht_pos.le
              linarith [show t * ((1 / 2 : ℝ) ^ K * (Real.log (M : ℝ)) ^ K) = θ by
                dsimp [θ]; ring],
      by have := mul_le_mul_of_nonneg_left hderiv_hi ht_pos.le; linarith⟩
  have hmono : ∀ n₁ ∈ Finset.Ico (M₁ + 1) M, ∀ n₂ ∈ Finset.Ico (M₁ + 1) M, n₁ ≤ n₂ →
      t * garaevPhase K ((n₁ + 1 : ℕ) : ℝ) - t * garaevPhase K (n₁ : ℝ) ≤
        t * garaevPhase K ((n₂ + 1 : ℕ) : ℝ) - t * garaevPhase K (n₂ : ℝ) := by
    intro n₁ hn₁ n₂ hn₂ hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · rw [Finset.mem_Ico] at hn₁ hn₂
      obtain ⟨ξ₁, hξ₁, heq1⟩ := exists_garaevPhase_diff_eq K (by omega : 2 ≤ n₁)
      obtain ⟨ξ₂, hξ₂, heq2⟩ := exists_garaevPhase_diff_eq K (by omega : 2 ≤ n₂)
      have h12 : ((n₁ + 1 : ℕ) : ℝ) ≤ n₂ := by exact_mod_cast hlt
      have hd := (garaevPhaseDeriv_strictMonoOn hK.le
        (lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ n₁)) hξ₁.1)
        (lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ n₂)) hξ₂.1)
        (by linarith [hξ₁.2, hξ₂.1])).le
      rw [← mul_sub, ← mul_sub, heq1, heq2]; exact mul_le_mul_of_nonneg_left hd ht_pos.le
  have hkl := CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (M := M₁) (N := M)
    (φ := fun n ↦ t * garaevPhase K (n : ℝ)) (k := 0) hθ_pos (hθ_quarter.trans (by norm_num))
    (fun n hn ↦ by simpa [Nat.cast_add, Nat.cast_one] using hrange n hn)
    (Or.inl fun n₁ hn₁ n₂ hn₂ hle ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using hmono n₁ hn₁ n₂ hn₂ hle)
  have h1θ : 1 ≤ 1 / θ := (one_le_div hθ_pos).mpr (hθ_quarter.trans (by norm_num))
  have h2θ : 1 + 1 / θ ≤ 2 / θ := by linarith [(show 2 / θ = 1 / θ + 1 / θ by ring)]
  have hinv_eq : 1 / θ = (2 : ℝ) ^ K / (t * (Real.log (M : ℝ)) ^ K) := by
    dsimp [θ]; simp only [one_div]; rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [ht_pos.ne', hpowK_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) K).ne']
  exact (hkl.trans h2θ).trans_eq (by rw [show 2 / θ = 2 * (1 / θ) by ring, hinv_eq]; ring)

private lemma garaevScale_block_bound {K : ℝ} {M M₁ a b : ℕ} (hs : GaraevScale K M M₁)
    (haM₁ : M₁ ≤ a) (hab : a ≤ b) (hbM : b ≤ M) (hb2a : b ≤ 2 * a)
    {t : ℝ} (ht_lo : 1 / (4 * (Real.log (M : ℝ)) ^ K) ≤ t) (ht_hi : t ≤ 1 / 4) :
    ‖∑ n ∈ Finset.Ioc a b, CircleMethod.stdExp (t * garaevPhase K n)‖ ≤
      garaevBlkConst K * Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) := by
  have hK := hs.hK; obtain ⟨hlog1, _, _, hM₁_ge10, _, hlog_M₁, _, _⟩ := garaevScale_facts hs
  have ha1 : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have ha_pos : (0 : ℝ) < a := by linarith
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by have := hs.hM100; omega : 0 < M)
  have hpowK_pos : 0 < (Real.log (M : ℝ)) ^ K := Real.rpow_pos_of_pos (by linarith) _
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  set L_M : ℝ := (Real.log (M : ℝ)) ^ (K - 1)
  have hLM_pos : 0 < L_M := Real.rpow_pos_of_pos (by linarith) _
  set q : ℝ := t * L_M / a; set c_lo : ℝ := K / 2 * (1 / 2 : ℝ) ^ K
  set c_hi : ℝ := K ^ 2 * (2 : ℝ) ^ K; set lam2 : ℝ := c_lo * q; set U2 : ℝ := c_hi * q
  have hq_pos : 0 < q := by positivity
  have hc_lo_pos : 0 < c_lo := by positivity
  have hlam2_pos : 0 < lam2 := by positivity
  have hlog_a_ge : (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ Real.log (a : ℝ) := hlog_M₁.trans
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < M₁)) (by exact_mod_cast haM₁))
  have hd2 : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      lam2 ≤ t * garaevPhaseSecondDeriv K x ∧ t * garaevPhaseSecondDeriv K x ≤ U2 := by
    intro x hx; have hx_pos : 0 < x := by linarith [hx.1]
    have hlogx_ge := hlog_a_ge.trans (Real.log_le_log ha_pos hx.1)
    have hlogx_le : Real.log x ≤ 2 * Real.log (M : ℝ) := by
      have h1 := Real.log_le_log hx_pos
        (hx.2.trans (by exact_mod_cast (hbM.trans (by omega : M ≤ 2 * M)) : (b : ℝ) ≤ 2 * M))
      rw [Real.log_mul two_ne_zero hM_pos.ne'] at h1
      linarith [Real.log_le_log (by norm_num)
        (by exact_mod_cast (by have := hs.hM100; omega : 2 ≤ M) : (2 : ℝ) ≤ M)]
    have hpow_lo : (1 / 2 : ℝ) ^ K * L_M ≤ (Real.log x) ^ (K - 1) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlogx_ge (by linarith : 0 ≤ K - 1)
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (by norm_num)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith : K - 1 ≤ K)) hLM_pos.le).trans h1
    have hpow_hi : (Real.log x) ^ (K - 1) ≤ (2 : ℝ) ^ K * L_M := by
      have h1 := Real.rpow_le_rpow (by linarith) hlogx_le (by linarith : 0 ≤ K - 1)
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by linarith : K - 1 ≤ K)) hLM_pos.le)
    have hlogx_nn : 0 ≤ Real.log x := by linarith [hs.hlog_lin]
    have hnum_hi : K * (Real.log x) ^ (K - 1) + K * (K - 1) * (Real.log x) ^ (K - 2) ≤
        c_hi * L_M := by
      have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith [hs.hlog_lin] : (1 : ℝ) ≤ Real.log x) (by linarith : K - 2 ≤ K - 1))
        (by nlinarith : 0 ≤ K * (K - 1))
      exact (by linarith : _ ≤ K ^ 2 * (Real.log x) ^ (K - 1)).trans (by
        dsimp [c_hi]; nlinarith [Real.rpow_nonneg hlogx_nn (K - 1)])
    exact ⟨(by dsimp [lam2, c_lo, q]; ring : lam2 = t * ((2 * (a : ℝ))⁻¹ *
          (K * (1 / 2 : ℝ) ^ K * L_M))).trans_le (mul_le_mul_of_nonneg_left (mul_le_mul
          ((inv_le_inv₀ (by linarith) hx_pos).mpr
            (hx.2.trans (by exact_mod_cast hb2a : (b : ℝ) ≤ 2 * (a : ℝ))))
          (by linarith [mul_le_mul_of_nonneg_left hpow_lo (by linarith : 0 ≤ K),
            show 0 ≤ K * (K - 1) * (Real.log x) ^ (K - 2) from
              mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hlogx_nn _)])
          (by positivity) (by positivity)) ht_pos.le),
      (mul_le_mul_of_nonneg_left (mul_le_mul ((inv_le_inv₀ hx_pos ha_pos).mpr hx.1) hnum_hi
          (add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hlogx_nn _))
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hlogx_nn _)))
          (by positivity)) ht_pos.le).trans_eq (by dsimp [U2, c_hi, q]; ring)⟩
  have hvdc := norm_sum_Ioc_stdExp_le_second_deriv hab hlam2_pos
    (fun x hx ↦ (garaevPhase_hasDerivAt (lt_of_lt_of_le ha1 hx.1)).const_mul t)
    (fun x hx ↦ (garaevPhaseDeriv_hasDerivAt (lt_of_lt_of_le ha1 hx.1)).const_mul t) hd2
  have ha_le_M : (a : ℝ) ≤ M := by exact_mod_cast (hab.trans hbM)
  have hLM_le : L_M ≤ (Real.log (M : ℝ)) ^ K :=
    Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith)
  have hterm1 : 9 * ((b - a : ℕ) : ℝ) * U2 / Real.sqrt lam2 ≤
      (9 * c_hi / Real.sqrt c_lo) * Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) := by
    have hba_le : ((b - a : ℕ) : ℝ) ≤ a := by exact_mod_cast (by omega : b - a ≤ a)
    have hq_sqrt : (a : ℝ) * q / Real.sqrt q = Real.sqrt (t * (a : ℝ) * L_M) := by
      rw [show (a : ℝ) * q = t * L_M by dsimp [q]; field_simp [ha_pos.ne'],
        div_eq_iff (Real.sqrt_pos.mpr hq_pos).ne', ← Real.sqrt_mul (by positivity),
        show t * (a : ℝ) * L_M * q = (t * L_M) ^ 2 by dsimp [q]; field_simp [ha_pos.ne'],
        Real.sqrt_sq (by positivity)]
    have hle1 : 9 * ((b - a : ℕ) : ℝ) * U2 / Real.sqrt lam2 ≤
        (9 * c_hi / Real.sqrt c_lo) * ((a : ℝ) * q / Real.sqrt q) := by
      rw [show (9 * c_hi / Real.sqrt c_lo) * ((a : ℝ) * q / Real.sqrt q) =
        9 * (a : ℝ) * U2 / Real.sqrt lam2 by
          dsimp [U2, lam2]; rw [Real.sqrt_mul hc_lo_pos.le]; ring]
      gcongr
    have hsq_bd : Real.sqrt (t * (a : ℝ) * L_M) ≤
        Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) := by
      rw [← Real.sqrt_mul hM_pos.le]; refine Real.sqrt_le_sqrt ?_
      have : t * (a : ℝ) * L_M ≤ (1 / 4) * (M : ℝ) * (Real.log (M : ℝ)) ^ K := by gcongr
      nlinarith [show 0 ≤ (M : ℝ) * (Real.log (M : ℝ)) ^ K by positivity]
    calc 9 * ((b - a : ℕ) : ℝ) * U2 / Real.sqrt lam2
        ≤ (9 * c_hi / Real.sqrt c_lo) * ((a : ℝ) * q / Real.sqrt q) := hle1
      _ ≤ (9 * c_hi / Real.sqrt c_lo) * Real.sqrt (M : ℝ) *
            Real.sqrt ((Real.log (M : ℝ)) ^ K) := by
          rw [hq_sqrt, mul_assoc (9 * c_hi / Real.sqrt c_lo)]; gcongr
  have hterm2 : 28 / Real.sqrt lam2 ≤ (28 / Real.sqrt c_lo * (2 : ℝ) ^ K) *
      Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) := by
    have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
      simpa [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ 2 * K)
    have hlog_le : Real.log (M : ℝ) ≤ (Real.log (M : ℝ)) ^ K := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog1.le hK.le
    have htLM_ge : L_M / (4 * (Real.log (M : ℝ)) ^ K) ≤ t * L_M :=
      (mul_le_mul_of_nonneg_right ht_lo hLM_pos.le).trans_eq' (by ring)
    have hd : (Real.log (M : ℝ)) ^ K / L_M = Real.log (M : ℝ) := by
      dsimp [L_M]; rw [← Real.rpow_sub (by linarith), show K - (K - 1) = 1 by ring, Real.rpow_one]
    have hratio : (a : ℝ) / (t * L_M) ≤
        ((2 : ℝ) ^ K) ^ 2 * (M : ℝ) * (Real.log (M : ℝ)) ^ K := calc
      (a : ℝ) / (t * L_M) ≤ (M : ℝ) / (L_M / (4 * (Real.log (M : ℝ)) ^ K)) := by gcongr
      _ = 4 * (M : ℝ) * Real.log (M : ℝ) := by
          conv_rhs => rw [← hd]
          field_simp [hLM_pos.ne', hpowK_pos.ne']
      _ ≤ (2 : ℝ) ^ (2 * K) * (M : ℝ) * (Real.log (M : ℝ)) ^ K := by gcongr
      _ = ((2 : ℝ) ^ K) ^ 2 * (M : ℝ) * (Real.log (M : ℝ)) ^ K := by
          rw [show (2 : ℝ) ^ (2 * K) = ((2 : ℝ) ^ K) ^ 2 by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ K) 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring]
    have hsqrt_r : Real.sqrt ((a : ℝ) / (t * L_M)) ≤
        (2 : ℝ) ^ K * Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) := by
      have h1 := Real.sqrt_le_sqrt hratio
      rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul hM_pos.le] at h1; linarith
    rw [show 28 / Real.sqrt lam2 = (28 / Real.sqrt c_lo) * Real.sqrt ((a : ℝ) / (t * L_M)) by
        dsimp [lam2, q]; rw [Real.sqrt_mul hc_lo_pos.le, Real.sqrt_div (by positivity),
          Real.sqrt_div ha_pos.le]; field_simp,
      show (28 / Real.sqrt c_lo * (2 : ℝ) ^ K) * Real.sqrt (M : ℝ) *
        Real.sqrt ((Real.log (M : ℝ)) ^ K) = (28 / Real.sqrt c_lo) *
        ((2 : ℝ) ^ K * Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K)) by ring]; gcongr
  have hterm3 : (2 : ℝ) ≤ 2 * Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) := by
    have h1 : 1 ≤ Real.sqrt (M : ℝ) := Real.sqrt_one.symm.trans_le
      (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ M))
    have h2 : 1 ≤ Real.sqrt ((Real.log (M : ℝ)) ^ K) := Real.sqrt_one.symm.trans_le
      (Real.sqrt_le_sqrt (Real.one_le_rpow hlog1.le (by linarith)))
    nlinarith
  have hsum := add_le_add (add_le_add hterm1 hterm2) hterm3
  rw [show (9 * c_hi / Real.sqrt c_lo) * Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) +
    (28 / Real.sqrt c_lo * (2 : ℝ) ^ K) * Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) +
    2 * Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) = garaevBlkConst K *
    Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) by
      dsimp [garaevBlkConst, c_lo, c_hi]; ring] at hsum; linarith

private lemma garaevScale_tail_dyadic {K : ℝ} {M M₁ : ℕ} (hs : GaraevScale K M M₁)
    {t : ℝ} (ht_lo : 1 / (4 * (Real.log (M : ℝ)) ^ K) ≤ t) (ht_hi : t ≤ 1 / 4) :
    ‖∑ n ∈ Finset.Ioc M₁ M, CircleMethod.stdExp (t * garaevPhase K n)‖ ^ 2 ≤
      (M : ℝ) ^ 2 / (Real.log (M : ℝ)) ^ (K - 1) := by
  have hK := hs.hK; obtain ⟨hlog1, _, _, hM₁_ge10, hM₁_lt_M, _, _, _⟩ := garaevScale_facts hs
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by have := hs.hM100; omega : 0 < M)
  set k₀ : ℕ := Nat.log 2 M₁; set k₁ : ℕ := Nat.log 2 M
  set blk : ℕ → Finset ℕ := fun k ↦ Finset.Ioc (max M₁ (2 ^ k)) (min M (2 ^ (k + 1)))
  have hdisj : ((Finset.Icc k₀ k₁ : Finset ℕ) : Set ℕ).PairwiseDisjoint blk := fun i _ j _ hij ↦ by
    change Disjoint (blk i) (blk j); rw [Finset.disjoint_left]; intro n hni hnj
    simp only [blk, Finset.mem_Ioc] at hni hnj
    rcases lt_or_gt_of_ne hij with h | h <;>
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h <;> omega
  have hpart : Finset.Ioc M₁ M = (Finset.Icc k₀ k₁).biUnion blk := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc, blk]; constructor
    · intro ⟨hn1, hn2⟩; have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1)
      have hle := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0)
      exact ⟨Nat.log 2 (n - 1), ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩,
        max_lt hn1 (by omega), le_min hn2 (by omega)⟩
    · exact fun ⟨_, _, hn1, hn2⟩ ↦
        ⟨lt_of_le_of_lt (le_max_left _ _) hn1, hn2.trans (min_le_left _ _)⟩
  have hblk_bd : ∀ k ∈ Finset.Icc k₀ k₁,
      ‖∑ n ∈ blk k, CircleMethod.stdExp (t * garaevPhase K n)‖ ≤
        garaevBlkConst K * Real.sqrt (M : ℝ) * Real.sqrt ((Real.log (M : ℝ)) ^ K) := fun k _ ↦ by
    by_cases hne : max M₁ (2 ^ k) ≤ min M (2 ^ (k + 1))
    · exact garaevScale_block_bound hs (le_max_left _ _) hne (min_le_left _ _)
        ((min_le_right M (2 ^ (k + 1))).trans (by
          rw [pow_succ']; exact Nat.mul_le_mul_left 2 (le_max_right M₁ (2 ^ k)))) ht_lo ht_hi
    · dsimp [blk]; rw [Finset.Ioc_eq_empty_of_le (lt_of_not_ge hne).le, Finset.sum_empty, norm_zero]
      have := garaevBlkConst_pos hK; positivity
  have hcard_le : ((Finset.Icc k₀ k₁).card : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have hlog_pow : (k₁ : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
      have h2k : (2 : ℝ) ^ k₁ ≤ M := by
        exact_mod_cast Nat.pow_log_le_self 2 (by have := hs.hM100; omega)
      have := Real.log_le_log (by positivity) h2k; rwa [Real.log_pow] at this
    have hk₁_le : (k₁ : ℝ) ≤ 2 * Real.log (M : ℝ) := by nlinarith [half_lt_log_two]
    have hcr : ((Finset.Icc k₀ k₁).card : ℝ) ≤ (k₁ : ℝ) + 1 := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc k₀ k₁).card ≤ k₁ + 1)
    linarith
  have hsum_norm : ‖∑ n ∈ Finset.Ioc M₁ M, CircleMethod.stdExp (t * garaevPhase K n)‖ ≤
      (3 * garaevBlkConst K) * Real.log (M : ℝ) * Real.sqrt (M : ℝ) *
        Real.sqrt ((Real.log (M : ℝ)) ^ K) := by
    have := garaevBlkConst_pos hK; rw [hpart, Finset.sum_biUnion hdisj]
    exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hblk_bd).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))).trans
      ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring))
  have hlogK1_pos : 0 < (Real.log (M : ℝ)) ^ (K - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hsqrt_logs : Real.sqrt ((Real.log (M : ℝ)) ^ K) *
      Real.sqrt ((Real.log (M : ℝ)) ^ (K - 1)) ≤ (Real.log (M : ℝ)) ^ K := by
    rw [← Real.sqrt_mul (Real.rpow_nonneg (by linarith) _), ← Real.rpow_add (by linarith),
      show K + (K - 1) = 2 * K - 1 by ring]
    have hle :=
      (Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith : 2 * K - 1 ≤ 2 * K)).trans_eq
      (show (Real.log (M : ℝ)) ^ (2 * K) = ((Real.log (M : ℝ)) ^ K) ^ 2 by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; congr 1; ring)
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (Real.rpow_nonneg (by linarith) _))
  have hprod_bound : ‖∑ n ∈ Finset.Ioc M₁ M, CircleMethod.stdExp (t * garaevPhase K n)‖ *
      Real.sqrt ((Real.log (M : ℝ)) ^ (K - 1)) ≤ (M : ℝ) := calc
    _ ≤ (3 * garaevBlkConst K) * Real.log (M : ℝ) * (Real.sqrt ((Real.log (M : ℝ)) ^ K) *
          Real.sqrt ((Real.log (M : ℝ)) ^ (K - 1))) * Real.sqrt (M : ℝ) :=
        (mul_le_mul_of_nonneg_right hsum_norm (Real.sqrt_nonneg _)).trans_eq (by ring)
    _ ≤ ((3 * garaevBlkConst K) * (Real.log (M : ℝ)) ^ (K + 1)) * Real.sqrt (M : ℝ) := by
        have hp : Real.log (M : ℝ) * (Real.log (M : ℝ)) ^ K = (Real.log (M : ℝ)) ^ (K + 1) := by
          conv_rhs => rw [show K + 1 = 1 + K by ring, Real.rpow_add (by linarith), Real.rpow_one]
        rw [← hp]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_logs
          (mul_nonneg (mul_nonneg (by norm_num) (garaevBlkConst_pos hK).le)
            (by linarith))) (Real.sqrt_nonneg _)).trans_eq (by ring)
    _ ≤ Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := by
        have hg : (3 * garaevBlkConst K) * (Real.log (M : ℝ)) ^ (K + 1) ≤ Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact (mul_le_mul_of_nonneg_right (le_max_right 2 _)
            (Real.rpow_nonneg (by linarith) _)).trans hs.hlog_pow
        exact mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _)
    _ = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
  have hsq := pow_le_pow_left₀ (by positivity) hprod_bound 2
  rw [mul_pow, Real.sq_sqrt hlogK1_pos.le] at hsq; exact (le_div_iff₀ hlogK1_pos).mpr hsq

/-! ### 5. Main Energy Bounds (Garaev 2005, Corollary 2) -/

private lemma exists_garaevScale {K : ℝ} (hK : 1 < K) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      GaraevScale K M (Nat.floor ((M : ℝ) / (Real.log (M : ℝ)) ^ K)) := by
  have hC_pos : 0 < max 2 (3 * garaevBlkConst K) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hev_pow : ∀ᶠ x : ℝ in atTop,
      max 2 (3 * garaevBlkConst K) * (Real.log x) ^ (K + 1) ≤ x ^ (1 / 2 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (K + 1) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (inv_pos.mpr hC_pos), eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    have hmul := mul_le_mul_of_nonneg_left hx hC_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hmul
  have hev_all := (eventually_ge_atTop (100 : ℝ)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (4 * K + 4)).and hev_pow)
  rw [eventually_atTop] at hev_all; obtain ⟨R, hR⟩ := hev_all
  refine ⟨Nat.ceil R + 100, fun M hM ↦ ?_⟩
  obtain ⟨_, h1, h2⟩ := hR M ((Nat.le_ceil R).trans (by exact_mod_cast (by omega : Nat.ceil R ≤ M)))
  exact ⟨hK, by omega, h1, h2, rfl⟩

private lemma integral_zpow_neg4_le {δ δ₁ : ℝ} (hδ : 0 < δ) (hδδ₁ : δ ≤ δ₁) :
    ∫ t in δ..δ₁, t ^ (-4 : ℤ) ≤ (1 / 3 : ℝ) * δ ^ (-3 : ℤ) := by
  have hd : ∀ t ∈ Set.uIcc δ δ₁,
      HasDerivAt (fun x : ℝ ↦ -(1 / 3 : ℝ) * x ^ (-3 : ℤ)) (t ^ (-4 : ℤ)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hδδ₁, Set.mem_Icc] at ht
    exact ((hasDerivAt_zpow (-3) t (Or.inl (lt_of_lt_of_le hδ ht.1).ne')).const_mul
      (-(1 / 3 : ℝ))).congr_deriv (by norm_num; ring)
  have hz_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (-4 : ℤ)) volume δ δ₁ :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hδδ₁]; exact fun t ht ↦
      (continuousAt_zpow₀ _ _ (Or.inl (lt_of_lt_of_le hδ ht.1).ne')).continuousWithinAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hz_int]
  have hδ₁ : 0 ≤ (1 / 3 : ℝ) * δ₁ ^ (-3 : ℤ) := by have := hδ.trans_le hδδ₁; positivity
  linarith

private lemma garaevSeq_Icc3_addEnergy_le {K : ℝ} (hK : 1 < K) :
    ∃ C > 0, ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (E[(Finset.Icc 3 M).image (garaevSeq K)] : ℝ) ≤
        C * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (K - 1) ∧
      (Real.log (M : ℝ)) ^ (K - 1) ≤ (M : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := exists_garaevScale hK
  set C₀ : ℝ := 8 * Real.pi ^ 2 * (2 + 2 * (1 + (2 * (2 : ℝ) ^ K) ^ 4 / 3 + 2))
  refine ⟨C₀, by positivity, max M₀ 100, by omega, fun M hM ↦ ?_⟩
  set M₁ : ℕ := Nat.floor ((M : ℝ) / (Real.log (M : ℝ)) ^ K)
  have hs : GaraevScale K M M₁ := hM₀ M ((le_max_left _ _).trans hM)
  obtain ⟨hlog1, _, _, hM₁_ge10, hM₁_lt_M, _, _, _⟩ := garaevScale_facts hs
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlog_Kp1_le : (Real.log (M : ℝ)) ^ (K - 1) ≤ (M : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith : K - 1 ≤ K + 1)
    have h2 : (Real.log (M : ℝ)) ^ (K + 1) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
      (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _)
        (by linarith [le_max_left (2 : ℝ) (3 * garaevBlkConst K)])).trans hs.hlog_pow
    have h3 : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ M)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    linarith
  refine ⟨?_, hlog_Kp1_le⟩
  set A : Finset ℕ := (Finset.Icc 3 M).image (garaevSeq K); let I : Finset ℕ := Finset.Icc 3 M
  let Q_I := ((I ×ˢ I) ×ˢ I ×ˢ I).filter
    fun q ↦ garaevSeq K q.1.1 + garaevSeq K q.2.1 = garaevSeq K q.1.2 + garaevSeq K q.2.2
  have hE_eq : E[A] = Q_I.card := by
    rw [Finset.addEnergy]; symm; have hinj := (garaevSeq_strictMonoOn hK.le).injOn
    refine Finset.card_bij (fun q _ ↦
      ((garaevSeq K q.1.1, garaevSeq K q.1.2), (garaevSeq K q.2.1, garaevSeq K q.2.2)))
      (fun q hq ↦ by
        simp only [Q_I, Finset.mem_filter, Finset.mem_product, A, Finset.mem_image] at hq ⊢
        exact ⟨⟨⟨⟨_, hq.1.1.1, rfl⟩, ⟨_, hq.1.1.2, rfl⟩⟩, ⟨_, hq.1.2.1, rfl⟩, ⟨_, hq.1.2.2, rfl⟩⟩,
          hq.2⟩)
      (fun q₁ h₁ q₂ h₂ e ↦ by
        simp only [Q_I, Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at h₁ h₂
        simp only [Prod.mk.injEq] at e
        have hm : ∀ x, 3 ≤ x → x ∈ Set.Ici 2 := fun _ hx ↦ by simp; omega
        exact Prod.ext (Prod.ext (hinj (hm _ h₁.1.1.1.1) (hm _ h₂.1.1.1.1) e.1.1)
          (hinj (hm _ h₁.1.1.2.1) (hm _ h₂.1.1.2.1) e.1.2))
          (Prod.ext (hinj (hm _ h₁.1.2.1.1) (hm _ h₂.1.2.1.1) e.2.1)
          (hinj (hm _ h₁.1.2.2.1) (hm _ h₂.1.2.2.1) e.2.2)))
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, A, Finset.mem_image] at hx
        obtain ⟨⟨⟨n₁, h1, _⟩, ⟨n₂, h2, _⟩⟩, ⟨⟨n₃, h3, _⟩, ⟨n₄, h4, _⟩⟩⟩ := hx.1
        exact ⟨((n₁, n₂), (n₃, n₄)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨h1, h2⟩, Finset.mem_product.mpr ⟨h3, h4⟩⟩,
          by dsimp only; omega⟩, by simp_all⟩)
  have hE_le_fejer : (E[A] : ℝ) ≤ Real.pi ^ 2 * ∫ t in (-1 / 4 : ℝ)..(1 / 4),
      (1 - 4 * |t|) * ‖∑ n ∈ I, CircleMethod.stdExp (t * garaevPhase K n)‖ ^ 4 := by
    rw [integral_fejer_norm_sum_pow_four]
    have hfl : ∀ m, 3 ≤ m → (garaevSeq K m : ℝ) ≤ garaevPhase K m ∧
        garaevPhase K m < (garaevSeq K m : ℝ) + 1 := fun m hm ↦ by
      rw [garaevSeq_def]; exact ⟨Nat.floor_le (garaevPhase_nonneg
        (by exact_mod_cast (by omega : 1 ≤ m))), Nat.lt_floor_add_one _⟩
    have hterm : ∀ q ∈ Q_I, (1 : ℝ) ≤ Real.pi ^ 2 * fejerWeight (garaevPhase K q.1.1 +
        garaevPhase K q.2.1 - garaevPhase K q.1.2 - garaevPhase K q.2.2) := fun q hq ↦ by
      simp only [Q_I, Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hq
      have h1 := hfl q.1.1 hq.1.1.1.1; have h2 := hfl q.2.1 hq.1.2.1.1
      have h3 := hfl q.1.2 hq.1.1.2.1; have h4 := hfl q.2.2 hq.1.2.2.1
      have : (garaevSeq K q.1.1 : ℝ) + (garaevSeq K q.2.1 : ℝ) =
          (garaevSeq K q.1.2 : ℝ) + (garaevSeq K q.2.2 : ℝ) := by exact_mod_cast hq.2
      exact (mul_le_mul_of_nonneg_left (inv_pi_sq_le_fejerWeight (abs_le.mpr
        ⟨by linarith, by linarith⟩)) (sq_pos_of_pos Real.pi_pos).le).trans_eq'
        (by field_simp [Real.pi_ne_zero])
    calc (E[A] : ℝ) = ∑ _q ∈ Q_I, (1 : ℝ) := by rw [hE_eq]; simp
      _ ≤ ∑ q ∈ (I ×ˢ I) ×ˢ I ×ˢ I, Real.pi ^ 2 * fejerWeight (garaevPhase K q.1.1 +
            garaevPhase K q.2.1 - garaevPhase K q.1.2 - garaevPhase K q.2.2) :=
          (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _)
            (fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (fejerWeight_nonneg _)))
      _ = Real.pi ^ 2 * ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ n₃ ∈ I, ∑ n₄ ∈ I, fejerWeight
            (garaevPhase K n₁ + garaevPhase K n₂ - garaevPhase K n₃ - garaevPhase K n₄) := by
          rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_product]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  let S₀ : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 3 M₁, CircleMethod.stdExp (t * garaevPhase K n)
  let S₁ : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Ioc M₁ M, CircleMethod.stdExp (t * garaevPhase K n)
  have hsum_split : ∀ t : ℝ, ∑ n ∈ I, CircleMethod.stdExp (t * garaevPhase K n) = S₀ t + S₁ t :=
    fun t ↦ by rw [show I = Finset.Icc 3 M₁ ∪ Finset.Ioc M₁ M by
      ext n; simp only [I, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)]
  have hcS₀ : Continuous fun t : ℝ ↦ (1 - 4 * |t|) * ‖S₀ t‖ ^ 4 := by dsimp [S₀]; fun_prop
  have hcS₁ : Continuous fun t : ℝ ↦ (1 - 4 * |t|) * ‖S₁ t‖ ^ 4 := by dsimp [S₁]; fun_prop
  have hcI : Continuous fun t : ℝ ↦
      (1 - 4 * |t|) * ‖∑ n ∈ I, CircleMethod.stdExp (t * garaevPhase K n)‖ ^ 4 := by fun_prop
  have hsplit_int : ∫ t in (-1 / 4 : ℝ)..(1 / 4),
        (1 - 4 * |t|) * ‖∑ n ∈ I, CircleMethod.stdExp (t * garaevPhase K n)‖ ^ 4 ≤
      8 * (∫ t in (-1 / 4 : ℝ)..(1 / 4), (1 - 4 * |t|) * ‖S₀ t‖ ^ 4) +
        8 * (∫ t in (-1 / 4 : ℝ)..(1 / 4), (1 - 4 * |t|) * ‖S₁ t‖ ^ 4) := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
      (hcI.intervalIntegrable (-1 / 4) (1 / 4))
      (((hcS₀.const_mul 8).add (hcS₁.const_mul 8)).intervalIntegrable (-1 / 4) (1 / 4))
      fun t ht ↦ by
        have hwt : 0 ≤ 1 - 4 * |t| := by have := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩; linarith
        have h2 : (‖S₀ t‖ + ‖S₁ t‖) ^ 2 ≤ 2 * ‖S₀ t‖ ^ 2 + 2 * ‖S₁ t‖ ^ 2 := by
          nlinarith [sq_nonneg (‖S₀ t‖ - ‖S₁ t‖)]
        have h3 := pow_le_pow_left₀ (by positivity) h2 2; rw [← pow_mul] at h3
        have htri : ‖S₀ t + S₁ t‖ ^ 4 ≤ 8 * ‖S₀ t‖ ^ 4 + 8 * ‖S₁ t‖ ^ 4 := by
          nlinarith [(pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans h3,
            sq_nonneg (‖S₀ t‖ ^ 2 - ‖S₁ t‖ ^ 2)]
        rw [hsum_split t]; exact (mul_le_mul_of_nonneg_left htri hwt).trans_eq (by dsimp; ring)
    have hadd := intervalIntegral.integral_add (μ := volume)
      ((hcS₀.const_mul 8).intervalIntegrable (-1 / 4) (1 / 4))
      ((hcS₁.const_mul 8).intervalIntegrable (-1 / 4) (1 / 4))
    simp only [Pi.add_apply, intervalIntegral.integral_const_mul] at hle hadd; linarith
  have hlogK_pos : 0 < (Real.log (M : ℝ)) ^ K := Real.rpow_pos_of_pos (by linarith) _
  have hlogK1_pos : 0 < (Real.log (M : ℝ)) ^ (K - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hS₀_bound : ∫ t in (-1 / 4 : ℝ)..(1 / 4), (1 - 4 * |t|) * ‖S₀ t‖ ^ 4 ≤
      2 * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (K - 1) := by
    have hcard_S₀ : ((Finset.Icc 3 M₁).card : ℝ) ≤ M₁ := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 3 M₁).card ≤ M₁)
    have hcs : Continuous fun t : ℝ ↦ (1 - 4 * |t|) * ‖S₀ t‖ ^ 2 := by dsimp [S₀]; fun_prop
    have hint := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
      (hcS₀.intervalIntegrable (-1 / 4) (1 / 4))
      ((hcs.const_mul ((M₁ : ℝ) ^ 2)).intervalIntegrable (-1 / 4) (1 / 4)) fun t ht ↦ by
        have hwt : 0 ≤ 1 - 4 * |t| := by have := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩; linarith
        have hnorm : ‖S₀ t‖ ≤ (M₁ : ℝ) := by
          dsimp [S₀]
          exact ((norm_sum_le _ _).trans_eq (by
            simp only [CircleMethod.norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one])).trans
            hcard_S₀
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        rw [show (1 - 4 * |t|) * ‖S₀ t‖ ^ 4 = ‖S₀ t‖ ^ 2 * ((1 - 4 * |t|) * ‖S₀ t‖ ^ 2) by ring]
        gcongr
    rw [intervalIntegral.integral_const_mul] at hint
    have hl2 : ∫ t in (-1 / 4 : ℝ)..(1 / 4), (1 - 4 * |t|) * ‖S₀ t‖ ^ 2 ≤ 2 * (M₁ : ℝ) :=
      (integral_fejer_norm_sum_sq_le hK.le (Finset.Icc 3 M₁)
        (fun n hn ↦ (Finset.mem_Icc.mp hn).1)).trans
        (mul_le_mul_of_nonneg_left hcard_S₀ (by norm_num))
    have hM₁_le : (M₁ : ℝ) ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ K := by
      dsimp [M₁]; exact Nat.floor_le (by positivity)
    have hpow_le := Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith : K - 1 ≤ 3 * K)
    have hM₁_cub : 2 * (M₁ : ℝ) ^ 3 ≤ 2 * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (3 * K) := by
      have hc : (M₁ : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (3 * K) :=
        (pow_le_pow_left₀ (by positivity) hM₁_le 3).trans_eq (by
          rw [div_pow, ← Real.rpow_natCast ((Real.log (M : ℝ)) ^ K) 3,
            ← Real.rpow_mul (by linarith), Nat.cast_ofNat, mul_comm K 3])
      exact (mul_le_mul_of_nonneg_left hc (by norm_num)).trans_eq (by ring)
    exact ((((hint.trans (mul_le_mul_of_nonneg_left hl2 (sq_nonneg _))).trans_eq
      (by ring)).trans hM₁_cub).trans (by gcongr))
  have hS₁_even : ∫ t in (-1 / 4 : ℝ)..(1 / 4), (1 - 4 * |t|) * ‖S₁ t‖ ^ 4 =
      2 * ∫ t in (0 : ℝ)..(1 / 4), (1 - 4 * t) * ‖S₁ t‖ ^ 4 := by
    have hne : ∀ t : ℝ, ‖S₁ (-t)‖ = ‖S₁ t‖ := fun t ↦ by
      rw [show S₁ (-t) = (starRingEnd ℂ) (S₁ t) by
        dsimp [S₁]; rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
          rw [← Complex.star_def, CircleMethod.star_stdExp, neg_mul], ← Complex.star_def, norm_star]
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring,
      integral_even_symm hcS₁ (fun t ↦ by rw [abs_neg, hne]) (1 / 4)]
    congr 1; exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4), Set.mem_Icc] at ht
      rw [abs_of_nonneg ht.1]
  set δ : ℝ := 1 / ((M : ℝ) * (Real.log (M : ℝ)) ^ (K - 1))
  set δ₁ : ℝ := 1 / (4 * (Real.log (M : ℝ)) ^ K)
  obtain ⟨hδ_lt_δ₁, hδ₁_lt⟩ := garaevScale_delta_lt_delta1 hs
  have hδ_pos : 0 < δ := by positivity
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hcp : Continuous fun t : ℝ ↦ (1 - 4 * t) * ‖S₁ t‖ ^ 4 := by dsimp [S₁]; fun_prop
  have h01 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcp.intervalIntegrable 0 δ) (hcp.intervalIntegrable δ δ₁)
  have h02 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcp.intervalIntegrable 0 δ₁) (hcp.intervalIntegrable δ₁ (1 / 4))
  have hcard_S₁ : ((Finset.Ioc M₁ M).card : ℝ) ≤ M := by
    exact_mod_cast (by rw [Nat.card_Ioc]; omega : (Finset.Ioc M₁ M).card ≤ M)
  have hI1 : ∫ t in (0 : ℝ)..δ, (1 - 4 * t) * ‖S₁ t‖ ^ 4 ≤
      (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (K - 1) := by
    have hint := intervalIntegral.integral_mono_on (μ := volume) hδ_pos.le
      (hcp.intervalIntegrable 0 δ) intervalIntegrable_const fun t ht ↦ by
        have hnorm : ‖S₁ t‖ ≤ (M : ℝ) := by
          dsimp [S₁]; exact ((norm_sum_le _ _).trans_eq (by
            simp only [CircleMethod.norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one])).trans
            hcard_S₁
        exact (mul_le_mul (by linarith [ht.1]) (pow_le_pow_left₀ (norm_nonneg _) hnorm 4)
          (by positivity) (by norm_num)).trans_eq (one_mul _)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    exact hint.trans_eq (by dsimp [δ]; field_simp [hM_pos.ne', hlogK1_pos.ne'])
  have hI2 : ∫ t in δ..δ₁, (1 - 4 * t) * ‖S₁ t‖ ^ 4 ≤
      ((2 * (2 : ℝ) ^ K) ^ 4 / 3) * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (K - 1) := by
    set C_kl : ℝ := (2 * (2 : ℝ) ^ K) / (Real.log (M : ℝ)) ^ K
    have hz_int : IntervalIntegrable (fun t : ℝ ↦ C_kl ^ 4 * t ^ (-4 : ℤ)) volume δ δ₁ := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ_lt_δ₁.le]
      exact fun t ht ↦ (continuousAt_const.mul
        (continuousAt_zpow₀ _ _ (Or.inl (lt_of_lt_of_le hδ_pos ht.1).ne'))).continuousWithinAt
    have hint := intervalIntegral.integral_mono_on (μ := volume) hδ_lt_δ₁.le
      (hcp.intervalIntegrable δ δ₁) hz_int fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
        have h4 := pow_le_pow_left₀ (norm_nonneg _)
          (garaevScale_tail_kusminLandau hs ht_pos ht.2) 4
        have h4_eq : (2 * (2 : ℝ) ^ K) ^ 4 / (t * (Real.log (M : ℝ)) ^ K) ^ 4 =
            C_kl ^ 4 * t ^ (-4 : ℤ) := by
          dsimp [C_kl]; rw [div_pow, mul_pow, show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg,
            zpow_natCast]; ring
        rw [div_pow] at h4
        exact ((mul_le_mul_of_nonneg_right (by linarith [ht.1] : 1 - 4 * t ≤ 1)
          (pow_nonneg (norm_nonneg _) 4)).trans_eq (one_mul _)).trans (h4.trans_eq h4_eq)
    rw [intervalIntegral.integral_const_mul] at hint
    have hδ_inv : δ ^ (-3 : ℤ) = (M : ℝ) ^ 3 * (Real.log (M : ℝ)) ^ (3 * K - 3) := by
      dsimp [δ]; rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, one_div, inv_pow,
        inv_inv, mul_pow, ← Real.rpow_natCast ((Real.log (M : ℝ)) ^ (K - 1)) 3,
        ← Real.rpow_mul (by linarith), Nat.cast_ofNat, show (K - 1) * 3 = 3 * K - 3 by ring]
    have hpow_le := Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith : K - 1 ≤ K + 3)
    have hsub : (Real.log (M : ℝ)) ^ (3 * K - 3) / ((Real.log (M : ℝ)) ^ K) ^ 4 =
        1 / (Real.log (M : ℝ)) ^ (K + 3) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith), Nat.cast_ofNat,
        ← Real.rpow_sub (by linarith), show 3 * K - 3 - K * 4 = -(K + 3) by ring,
        Real.rpow_neg (by linarith), one_div]
    have hdiv_le : ((2 * (2 : ℝ) ^ K) ^ 4 / 3) * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (K + 3) ≤
        ((2 * (2 : ℝ) ^ K) ^ 4 / 3) * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (K - 1) := by gcongr
    exact (hint.trans (mul_le_mul_of_nonneg_left (integral_zpow_neg4_le hδ_pos hδ_lt_δ₁.le)
      (by positivity))).trans ((le_of_eq (by
        dsimp [C_kl]; rw [hδ_inv, div_pow, show ((2 * (2 : ℝ) ^ K) ^ 4 /
          ((Real.log (M : ℝ)) ^ K) ^ 4) * ((1 / 3 : ℝ) * ((M : ℝ) ^ 3 *
          (Real.log (M : ℝ)) ^ (3 * K - 3))) = ((2 * (2 : ℝ) ^ K) ^ 4 / 3) * (M : ℝ) ^ 3 *
          ((Real.log (M : ℝ)) ^ (3 * K - 3) / ((Real.log (M : ℝ)) ^ K) ^ 4) by ring, hsub]
        ring)).trans hdiv_le)
  have hI3 : ∫ t in δ₁..(1 / 4), (1 - 4 * t) * ‖S₁ t‖ ^ 4 ≤
      2 * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (K - 1) := by
    have hcs1 : Continuous fun t : ℝ ↦ (1 - 4 * t) * ‖S₁ t‖ ^ 2 := by dsimp [S₁]; fun_prop
    have hcs2 : Continuous fun t : ℝ ↦ (1 - 4 * |t|) * ‖S₁ t‖ ^ 2 := by dsimp [S₁]; fun_prop
    have hint := intervalIntegral.integral_mono_on (μ := volume) hδ₁_lt.le
      (hcp.intervalIntegrable δ₁ (1 / 4))
      ((hcs1.const_mul ((M : ℝ) ^ 2 / (Real.log (M : ℝ)) ^ (K - 1))).intervalIntegrable
        δ₁ (1 / 4)) fun t ht ↦ by
        have : 0 ≤ 1 - 4 * t := by linarith [ht.2]
        have := garaevScale_tail_dyadic hs ht.1 ht.2
        rw [show (1 - 4 * t) * ‖S₁ t‖ ^ 4 = ‖S₁ t‖ ^ 2 * ((1 - 4 * t) * ‖S₁ t‖ ^ 2) by ring]
        gcongr
    rw [intervalIntegral.integral_const_mul] at hint
    have hl2 : ∫ t in δ₁..(1 / 4), (1 - 4 * t) * ‖S₁ t‖ ^ 2 ≤ 2 * (M : ℝ) := by
      have heq := intervalIntegral.integral_congr (μ := volume) (a := δ₁) (b := 1 / 4)
        (f := fun t ↦ (1 - 4 * t) * ‖S₁ t‖ ^ 2) (g := fun t ↦ (1 - 4 * |t|) * ‖S₁ t‖ ^ 2)
        fun t ht ↦ by
          dsimp only; rw [Set.uIcc_of_le hδ₁_lt.le, Set.mem_Icc] at ht
          rw [abs_of_nonneg (hδ₁_pos.le.trans ht.1)]
      have hnn : 0 ≤ ∫ t in (-1 / 4 : ℝ)..δ₁, (1 - 4 * |t|) * ‖S₁ t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith : (-1 / 4 : ℝ) ≤ δ₁) fun t ht ↦ mul_nonneg
          (by have := abs_le.mpr ⟨by linarith [ht.1], ht.2.trans hδ₁_lt.le⟩; linarith)
          (sq_nonneg _)
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcs2.intervalIntegrable (-1 / 4) δ₁) (hcs2.intervalIntegrable δ₁ (1 / 4))
      have htot := (integral_fejer_norm_sum_sq_le hK.le (Finset.Ioc M₁ M)
        (fun n hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega)).trans
        (mul_le_mul_of_nonneg_left hcard_S₁ (by norm_num))
      linarith
    exact (hint.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))).trans_eq (by ring)
  have hS₁_bound : ∫ t in (-1 / 4 : ℝ)..(1 / 4), (1 - 4 * |t|) * ‖S₁ t‖ ^ 4 ≤
      (2 * (1 + (2 * (2 : ℝ) ^ K) ^ 4 / 3 + 2)) * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ (K - 1) := by
    rw [hS₁_even, ← h02, ← h01]
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hI1 hI2) hI3) (by norm_num)).trans_eq
      (by ring)
  exact (hE_le_fejer.trans (mul_le_mul_of_nonneg_left (hsplit_int.trans (add_le_add
    (mul_le_mul_of_nonneg_left hS₀_bound (by norm_num))
    (mul_le_mul_of_nonneg_left hS₁_bound (by norm_num)))) (sq_nonneg _))).trans_eq
    (by dsimp [C₀]; ring)

private lemma addEnergy_union_le (A B : Finset ℕ) :
    E[A ∪ B] ≤ E[A] + 4 * B.card * (A ∪ B).card ^ 2 := by
  let U := A ∪ B
  let Q := ((U ×ˢ U) ×ˢ U ×ˢ U).filter (fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2)
  let Q_A := ((A ×ˢ A) ×ˢ A ×ˢ A).filter (fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2)
  let Q₁ := Q.filter (·.1.1 ∈ B); let Q₂ := Q.filter (·.2.1 ∈ B)
  let Q₃ := Q.filter (·.1.2 ∈ B); let Q₄ := Q.filter (·.2.2 ∈ B)
  have hcov : Q ⊆ Q_A ∪ Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄ := fun q hq ↦ by
    simp only [Q, Q_A, Q₁, Q₂, Q₃, Q₄, U, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product] at hq ⊢
    by_cases h1 : q.1.1 ∈ B; · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, h1⟩)))
    by_cases h2 : q.2.1 ∈ B; · exact Or.inl (Or.inl (Or.inr ⟨hq, h2⟩))
    by_cases h3 : q.1.2 ∈ B; · exact Or.inl (Or.inr ⟨hq, h3⟩)
    by_cases h4 : q.2.2 ∈ B; · exact Or.inr ⟨hq, h4⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨hq.1.1.1.resolve_right h1,
      hq.1.1.2.resolve_right h3⟩, ⟨hq.1.2.1.resolve_right h2,
      hq.1.2.2.resolve_right h4⟩⟩, hq.2⟩)))
  have hQ1 : Q₁.card ≤ B.card * U.card ^ 2 :=
    (Finset.card_le_card_of_injOn (t := B ×ˢ U ×ˢ U) (fun q ↦ (q.1.1, (q.2.1, q.1.2)))
      (fun q hq ↦ by
        simp only [Q₁, Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨hq.2, hq.1.1.2.1, hq.1.1.1.2⟩)
      (fun q₁ h₁ q₂ h₂ e ↦ by
        simp only [Q₁, Q, Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at h₁ h₂ e
        exact Prod.ext (Prod.ext e.1 e.2.2) (Prod.ext e.2.1 (by omega)))).trans_eq
      (by simp [Finset.card_product, sq])
  have hmap : ∀ {S : Finset ((ℕ × ℕ) × (ℕ × ℕ))},
      ∀ f : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ),
      (∀ q ∈ S, f q ∈ Q₁) → (∀ q₁ ∈ S, ∀ q₂ ∈ S, f q₁ = f q₂ → q₁ = q₂) →
      S.card ≤ B.card * U.card ^ 2 := fun {S} f hf hi ↦
    (Finset.card_le_card_of_injOn (t := Q₁) f (fun _ hq ↦ hf _ (Finset.mem_coe.mp hq))
      (fun _ h₁ _ h₂ e ↦ hi _ (Finset.mem_coe.mp h₁) _ (Finset.mem_coe.mp h₂) e)).trans hQ1
  have hQ2 : Q₂.card ≤ B.card * U.card ^ 2 := hmap (fun q ↦ ((q.2.1, q.1.2), (q.1.1, q.2.2)))
    (fun q hq ↦ by
      simp only [Q₂, Q₁, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨⟨hq.1.1.2.1, hq.1.1.1.2⟩, ⟨hq.1.1.1.1, hq.1.1.2.2⟩⟩, by omega⟩, hq.2⟩)
    (fun _ _ _ _ e ↦ by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext e.2.1 e.1.2) (Prod.ext e.1.1 e.2.2))
  have hQ3 : Q₃.card ≤ B.card * U.card ^ 2 := hmap (fun q ↦ ((q.1.2, q.1.1), (q.2.2, q.2.1)))
    (fun q hq ↦ by
      simp only [Q₃, Q₁, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨⟨hq.1.1.1.2, hq.1.1.1.1⟩, ⟨hq.1.1.2.2, hq.1.1.2.1⟩⟩, by omega⟩, hq.2⟩)
    (fun _ _ _ _ e ↦ by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext e.1.2 e.1.1) (Prod.ext e.2.2 e.2.1))
  have hQ4 : Q₄.card ≤ B.card * U.card ^ 2 := hmap (fun q ↦ ((q.2.2, q.1.1), (q.1.2, q.2.1)))
    (fun q hq ↦ by
      simp only [Q₄, Q₁, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨⟨hq.1.1.2.2, hq.1.1.1.1⟩, ⟨hq.1.1.1.2, hq.1.1.2.1⟩⟩, by omega⟩, hq.2⟩)
    (fun _ _ _ _ e ↦ by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext e.1.2 e.2.1) (Prod.ext e.2.2 e.1.1))
  rw [Finset.addEnergy]; change Q.card ≤ _; rw [Finset.addEnergy]; change Q.card ≤ Q_A.card + _
  linarith [Finset.card_le_card hcov, Finset.card_union_le (Q_A ∪ Q₁ ∪ Q₂ ∪ Q₃) Q₄,
    Finset.card_union_le (Q_A ∪ Q₁ ∪ Q₂) Q₃, Finset.card_union_le (Q_A ∪ Q₁) Q₂,
    Finset.card_union_le Q_A Q₁, hQ1, hQ2, hQ3, hQ4,
    (show B.card * U.card ^ 2 = B.card * (A ∪ B).card ^ 2 from rfl)]

private lemma addEnergy_prefixSet_le_cube (a : ℕ → ℕ) (N : ℕ) :
    (E[prefixSet a N] : ℝ) ≤ (N : ℝ) ^ 3 := by
  have hcard : (prefixSet a N).card ≤ N := by
    rw [prefixSet_def]; exact Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
  exact_mod_cast (addEnergy_le_card_cube (prefixSet a N)).trans (Nat.pow_le_pow_left hcard 3)

private lemma addEnergy_prefixSet_le_of_small (a : ℕ → ℕ) {K : ℝ} (hK : 1 < K)
    {M₀ N : ℕ} (hN : 2 ≤ N) (hNM : N < M₀) :
    (E[prefixSet a N] : ℝ) ≤
      (Real.log (M₀ : ℝ)) ^ (K - 1) * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (K - 1) := by
  have hlogN : 0 < Real.log (N : ℝ) := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast hN : (2 : ℝ) ≤ N))
  have hpowN : 0 < (Real.log (N : ℝ)) ^ (K - 1) := Real.rpow_pos_of_pos hlogN _
  have hpow_le : (Real.log (N : ℝ)) ^ (K - 1) ≤ (Real.log (M₀ : ℝ)) ^ (K - 1) :=
    Real.rpow_le_rpow hlogN.le (Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
      (by exact_mod_cast hNM.le)) (by linarith)
  exact (le_div_iff₀ hpowN).mpr ((mul_le_mul (addEnergy_prefixSet_le_cube a N) hpow_le
    hpowN.le (by positivity)).trans_eq (by ring))

/-- **Garaev's additive energy bound**: for every `K ≥ 1`, there exists `C_G > 0` such that
for all `N ≥ 2`, the prefix set $A_N = \{\lfloor n (\log n)^K \rfloor : 1 \le n \le N\}$
satisfies $E[A_N] \le C_G N^3 / (\log N)^{K - 1}$. -/
theorem garaev_cor2_addEnergy_le {K : ℝ} (hK : 1 ≤ K) :
    ∃ C_G > 0, ∀ N : ℕ, 2 ≤ N →
      (E[prefixSet (garaevSeq K) N] : ℝ) ≤
        C_G * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (K - 1) := by
  rcases eq_or_lt_of_le hK with rfl | hK1
  · exact ⟨1, zero_lt_one, fun N _ ↦ by
      rw [sub_self, Real.rpow_zero, div_one, one_mul]; exact addEnergy_prefixSet_le_cube _ N⟩
  · obtain ⟨C, hC_pos, M₀, _, hM₀⟩ := garaevSeq_Icc3_addEnergy_le hK1
    set C_G : ℝ := max (C + 8) ((Real.log (M₀ : ℝ)) ^ (K - 1))
    refine ⟨C_G, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun N hN ↦ ?_⟩
    have hpowN : 0 < (Real.log (N : ℝ)) ^ (K - 1) := Real.rpow_pos_of_pos
      ((Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN : (2 : ℝ) ≤ N))) _
    by_cases hNM : M₀ ≤ N
    · obtain ⟨hE_M, hlog_le_N⟩ := hM₀ N hNM
      set A := (Finset.Icc 3 N).image (garaevSeq K); set B := (Finset.Icc 1 2).image (garaevSeq K)
      have hsub : prefixSet (garaevSeq K) N ⊆ A ∪ B := fun x hx ↦ by
        rw [mem_prefixSet] at hx; obtain ⟨n, hn, rfl⟩ := hx; rw [Finset.mem_Icc] at hn
        simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        rcases le_or_gt n 2 with h2 | h3 <;> [exact Or.inr ⟨n, ⟨hn.1, h2⟩, rfl⟩;
          exact Or.inl ⟨n, ⟨h3, hn.2⟩, rfl⟩]
      have hU_card : (A ∪ B).card ≤ N := (Finset.card_le_card (fun x hx ↦ by
        simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx ⊢
        rcases hx with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ <;> exact ⟨n, ⟨by omega, by omega⟩, rfl⟩ :
          A ∪ B ⊆ (Finset.Icc 1 N).image (garaevSeq K))).trans
        (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
      have hE_tot : (E[prefixSet (garaevSeq K) N] : ℝ) ≤ (E[A] : ℝ) + 8 * (N : ℝ) ^ 2 := by
        have hB : B.card ≤ 2 := Finset.card_image_le.trans (by rw [Nat.card_Icc])
        have h4B : 4 * B.card * (A ∪ B).card ^ 2 ≤ 8 * N ^ 2 :=
          (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB) (Nat.pow_le_pow_left hU_card 2)).trans_eq
            (by ring)
        exact_mod_cast (Finset.addEnergy_mono hsub hsub).trans
          ((addEnergy_union_le A B).trans (Nat.add_le_add_left h4B _))
      have h8_le : 8 * (N : ℝ) ^ 2 ≤ 8 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (K - 1) :=
        (le_div_iff₀ hpowN).mpr ((mul_le_mul_of_nonneg_left hlog_le_N (by positivity)).trans_eq
          (by ring))
      have hC8 : C + 8 ≤ C_G := le_max_left _ _
      have hsum_le : (E[A] : ℝ) + 8 * (N : ℝ) ^ 2 ≤
          (C + 8) * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (K - 1) :=
        (add_le_add hE_M h8_le).trans_eq (by ring)
      exact (hE_tot.trans hsum_le).trans (by gcongr)
    · push Not at hNM
      exact (addEnergy_prefixSet_le_of_small (garaevSeq K) hK1 hN hNM).trans
        (by gcongr; exact le_max_right _ _)

/-- **Garaev's additive energy bound for the shifted strictly increasing sequence**: for every
`K ≥ 1`, there exists `C_G > 0` such that for all `N ≥ 2`, the prefix set
$A_N = \{\lfloor (n + 2) (\log (n + 2))^K \rfloor : 1 \le n \le N\}$ satisfies
$E[A_N] \le C_G N^3 / (\log N)^{K - 1}$. -/
theorem garaev_cor2_addEnergy_shifted_le {K : ℝ} (hK : 1 ≤ K) :
    ∃ C_G > 0, ∀ N : ℕ, 2 ≤ N →
      (E[prefixSet (garaevSeqShifted K) N] : ℝ) ≤
        C_G * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (K - 1) := by
  rcases eq_or_lt_of_le hK with rfl | hK1
  · exact ⟨1, zero_lt_one, fun N _ ↦ by
      rw [sub_self, Real.rpow_zero, div_one, one_mul]; exact addEnergy_prefixSet_le_cube _ N⟩
  · obtain ⟨C, hC_pos, M₀, _, hM₀⟩ := garaevSeq_Icc3_addEnergy_le hK1
    set C_G : ℝ := max (8 * C) ((Real.log (M₀ : ℝ)) ^ (K - 1))
    refine ⟨C_G, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun N hN ↦ ?_⟩
    have hlogN : 0 < Real.log (N : ℝ) := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN : (2 : ℝ) ≤ N))
    have hpref_eq : prefixSet (garaevSeqShifted K) N =
        (Finset.Icc 3 (N + 2)).image (garaevSeq K) := by
      ext x; simp only [mem_prefixSet, Finset.mem_image, Finset.mem_Icc, garaevSeqShifted_eq]
      exact ⟨fun ⟨n, hn, hx⟩ ↦ ⟨n + 2, ⟨by omega, by omega⟩, hx⟩, fun ⟨m, hm, hx⟩ ↦
        ⟨m - 2, ⟨by omega, by omega⟩, by rw [Nat.sub_add_cancel (by omega)]; exact hx⟩⟩
    by_cases hNM : M₀ ≤ N
    · obtain ⟨hE_M, _⟩ := hM₀ (N + 2) (by omega)
      have hN2_le : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 2 ≤ 2 * N)
      have hlog_le : (Real.log (N : ℝ)) ^ (K - 1) ≤ (Real.log ((N + 2 : ℕ) : ℝ)) ^ (K - 1) :=
        Real.rpow_le_rpow hlogN.le (Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
          (by exact_mod_cast (by omega : N ≤ N + 2) : (N : ℝ) ≤ (N + 2 : ℕ))) (by linarith)
      have h8C : 8 * C ≤ C_G := le_max_left _ _; rw [hpref_eq]
      exact ((hE_M.trans (by gcongr : C * ((N + 2 : ℕ) : ℝ) ^ 3 /
          (Real.log ((N + 2 : ℕ) : ℝ)) ^ (K - 1) ≤
          C * (2 * (N : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ (K - 1))).trans_eq
        (by ring : C * (2 * (N : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ (K - 1) =
          (8 * C) * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (K - 1))).trans (by gcongr)
    · push Not at hNM
      exact (addEnergy_prefixSet_le_of_small (garaevSeqShifted K) hK1 hN hNM).trans
        (by gcongr; exact le_max_right _ _)

end Papers.arxiv_2506_15274
