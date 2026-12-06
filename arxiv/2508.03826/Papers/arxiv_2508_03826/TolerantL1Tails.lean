module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2508_03826.TolerantL1Moments
public import Papers.arxiv_2508_03826.TolerantL1Poisson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2508_03826.TolerantL1Jackson

/-!
# Poisson Tail Bounds & Hybrid Bin Estimators for Tolerant `ℓ₁` Testing

Numeric asymptotics, per-bin polynomial/empirical hybrid estimators (`smallBinEst`, `largeBinEst`,
`binEst`), and Poisson Chernoff tail wrappers for the sublinear `O(k / (ε² log k))` tolerant `ℓ₁`
tester in `Papers.arxiv_2508_03826.TolerantL1`.
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal Polynomial
open Cslib.Probability.PMF Filter

public section

section NumericAndDefBounds

theorem two_mul_dist_le_two {α : Type*} [Fintype α] (p q : PMF α) : 2 * dist p q ≤ 2 := by
  rw [Cslib.Probability.PMF.dist_eq]
  have h1 : 2 * ((∑ a : α, |(p a).toReal - (q a).toReal|) / 2) =
      ∑ a : α, |(p a).toReal - (q a).toReal| := by ring
  rw [h1]
  calc ∑ a : α, |(p a).toReal - (q a).toReal|
      ≤ ∑ a : α, ((p a).toReal + (q a).toReal) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have h := abs_sub (p a).toReal (q a).toReal
        rwa [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg] at h
    _ = ∑ a : α, (p a).toReal + ∑ a : α, (q a).toReal := Finset.sum_add_distrib
    _ = 1 + 1 := by rw [sum_toReal_pmf p, sum_toReal_pmf q]
    _ = 2 := by norm_num

theorem log_ge_103_of_ge_pow150 {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    (103 : ℝ) < Real.log (k : ℝ) := by
  have hk_real : ((2 : ℝ) ^ 150) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ 150 := by positivity
  have hlog_le : Real.log ((2 : ℝ) ^ 150) ≤ Real.log (k : ℝ) :=
    Real.log_le_log h2pow hk_real
  have hlog_pow : Real.log ((2 : ℝ) ^ 150) = 150 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have hlog2 := Real.log_two_gt_d9
  linarith

theorem m_bounds_of_ge_pow150 {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    1 ≤ Nat.floor (Real.log (k : ℝ) / 100) ∧
    Real.log (k : ℝ) / 200 ≤ (Nat.floor (Real.log (k : ℝ) / 100) : ℝ) ∧
    (Nat.floor (Real.log (k : ℝ) / 100) : ℝ) ≤ Real.log (k : ℝ) / 100 := by
  have h103 := log_ge_103_of_ge_pow150 hk
  set x : ℝ := Real.log (k : ℝ) / 100
  have hx1 : 1 ≤ x := by dsimp only [x]; linarith
  have hm1 : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx1)
  have hm_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm_ge : x / 2 ≤ (Nat.floor x : ℝ) := by
    by_cases hx2 : x < 2
    · have hm1' : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hm1
      linarith
    · push Not at hx2
      have hlt : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
      linarith
  refine ⟨hm1, ?_, hm_le⟩
  dsimp only [x] at hm_ge ⊢
  linarith

theorem pow_36_m_le {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    (36 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) ≤ Real.exp (0.04 * Real.log (k : ℝ)) := by
  set m := Nat.floor (Real.log (k : ℝ) / 100)
  have hm_le : (m : ℝ) ≤ Real.log (k : ℝ) / 100 := (m_bounds_of_ge_pow150 hk).2.2
  have h36 : (36 : ℝ) ≤ Real.exp 4 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have h4 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
    have hpow4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (36 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
  calc (36 : ℝ) ^ m ≤ (Real.exp 4) ^ m := pow_le_pow_left₀ (by norm_num) h36 m
    _ = Real.exp (4 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (0.04 * Real.log (k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith

theorem pow_576_m_le {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) ≤ Real.exp (0.07 * Real.log (k : ℝ)) := by
  set m := Nat.floor (Real.log (k : ℝ) / 100)
  have hm_le : (m : ℝ) ≤ Real.log (k : ℝ) / 100 := (m_bounds_of_ge_pow150 hk).2.2
  have h576 : (576 : ℝ) ≤ Real.exp 7 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have h7 : (2.7 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := by gcongr
    have hpow7 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (576 : ℝ) ≤ (2.7 : ℝ) ^ 7 by norm_num]
  calc (576 : ℝ) ^ m ≤ (Real.exp 7) ^ m := pow_le_pow_left₀ (by norm_num) h576 m
    _ = Real.exp (7 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (0.07 * Real.log (k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith

theorem log_pow_six_le {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    (Real.log (k : ℝ)) ^ 6 ≤ 720 * 10 ^ 6 * Real.exp (0.1 * Real.log (k : ℝ)) := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have h6 := Real.pow_div_factorial_le_exp (0.1 * Real.log (k : ℝ)) (by positivity) 6
  have hfac : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac, div_le_iff₀ (by norm_num)] at h6
  have hpow : (0.1 * Real.log (k : ℝ)) ^ 6 = (Real.log (k : ℝ)) ^ 6 / 10 ^ 6 := by ring
  rw [hpow, div_le_iff₀ (by norm_num)] at h6
  linarith

theorem exp_neg_mul_log_eq_inv_pow {k : ℕ} (hk : 2 ^ 150 ≤ k) (c : ℕ) :
    Real.exp (-((c : ℝ) * Real.log (k : ℝ))) = ((k : ℝ) ^ c)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := le_trans (by norm_num) hk
    exact_mod_cast this
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hk_pos]

theorem k_ge_pow10_45 {k : ℕ} (hk : 2 ^ 150 ≤ k) : (10 : ℝ) ^ 45 ≤ (k : ℝ) := by
  have hk' : 10 ^ 45 ≤ k := le_trans (by norm_num : 10 ^ 45 ≤ 2 ^ 150) hk
  exact_mod_cast hk'

theorem small_growth_le {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 2 *
        (Real.log (k : ℝ)) ^ 4 * (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) ≤
      (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
  have hm_le := (m_bounds_of_ge_pow150 hk).2.2
  have hm1 : (Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1 ≤ Real.log (k : ℝ) := by linarith
  have hsq : ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 2 * (Real.log (k : ℝ)) ^ 4 ≤
      (Real.log (k : ℝ)) ^ 6 := by
    have h2 := pow_le_pow_left₀ (by positivity) hm1 2
    nlinarith [pow_nonneg (show 0 ≤ Real.log (k : ℝ) by linarith) 4]
  have h6 := log_pow_six_le hk
  have h576 := pow_576_m_le hk
  have hexp83 : (720 : ℝ) * 10 ^ 26 ≤ Real.exp (0.83 * Real.log (k : ℝ)) := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have h80 : (80 : ℝ) ≤ 0.83 * Real.log (k : ℝ) := by linarith
    have hpow80 : (2.7 : ℝ) ^ 80 ≤ (Real.exp 1) ^ 80 := pow_le_pow_left₀ (by norm_num) h1.le 80
    have hexp80 : (Real.exp 1) ^ 80 = Real.exp 80 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (720 : ℝ) * 10 ^ 26 ≤ (2.7 : ℝ) ^ 80 := by norm_num
    exact hnum.trans (hpow80.trans (hexp80 ▸ Real.exp_le_exp.mpr h80))
  have hk_split : (k : ℝ) =
      Real.exp (0.17 * Real.log (k : ℝ)) * Real.exp (0.83 * Real.log (k : ℝ)) := by
    rw [← Real.exp_add, show 0.17 * Real.log (k : ℝ) + 0.83 * Real.log (k : ℝ) = Real.log (k : ℝ)
      by ring, Real.exp_log hk_pos]
  calc ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 2 *
          (Real.log (k : ℝ)) ^ 4 * (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100)
      ≤ (Real.log (k : ℝ)) ^ 6 * (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) := by
          gcongr
    _ ≤ (720 * 10 ^ 6 * Real.exp (0.1 * Real.log (k : ℝ))) *
          Real.exp (0.07 * Real.log (k : ℝ)) := by
          gcongr
    _ = 720 * 10 ^ 6 * Real.exp (0.17 * Real.log (k : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = (10 : ℝ) ^ (-20 : ℤ) * (Real.exp (0.17 * Real.log (k : ℝ)) * (720 * 10 ^ 26)) := by
          norm_num; ring
    _ ≤ (10 : ℝ) ^ (-20 : ℤ) *
          (Real.exp (0.17 * Real.log (k : ℝ)) * Real.exp (0.83 * Real.log (k : ℝ))) := by
          gcongr
    _ = (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) := by rw [← hk_split]

theorem large_growth_le {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 2 *
        (Real.log (k : ℝ)) ^ 2 * (36 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) ≤
      (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have h576 : (36 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) ≤
      (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) := by gcongr; norm_num
  have hlog : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity))
    (by positivity)).trans
    ((mul_le_mul_of_nonneg_left h576 (by positivity)).trans (small_growth_le hk))

end NumericAndDefBounds

section BinEstimatorDefs

/-- Chosen degree-`m` weighted Chebyshev–Jackson polynomial approximating `x ↦ |x - q₀|`
on `[0, 4 Δ₀]` for small-`q₀` bins (`0 ≤ q₀ ≤ Δ₀`). -/
noncomputable def smallBinPoly (m : ℕ) (Δ₀ q₀ : ℝ) : ℝ[X] :=
  if h : 0 < Δ₀ ∧ 0 ≤ q₀ ∧ q₀ ≤ Δ₀ ∧ 1 ≤ m then
    Classical.choose (exists_abs_sub_poly_small h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Chosen degree-`m` Chebyshev–Jackson polynomial approximating `t ↦ |t|` on `[-1, 1]`
for large-`q₀` bins. -/
noncomputable def unitAbsPoly (m : ℕ) : ℝ[X] :=
  if h : 1 ≤ m then Classical.choose (exists_abs_poly_unit h) else 0

theorem smallBinPoly_spec {m : ℕ} {Δ₀ q₀ : ℝ}
    (hΔ : 0 < Δ₀) (hq0 : 0 ≤ q₀) (hqΔ : q₀ ≤ Δ₀) (hm : 1 ≤ m) :
    (smallBinPoly m Δ₀ q₀).natDegree ≤ m ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (4 * Δ₀),
        |( |x - q₀| - (smallBinPoly m Δ₀ q₀).eval x )| ≤
          64 * Real.sqrt (q₀ * Δ₀) / (m : ℝ)) ∧
      (∀ j : ℕ, |(smallBinPoly m Δ₀ q₀).coeff j| * (2 * Δ₀) ^ j ≤
        40 * Δ₀ * (6 : ℝ) ^ m) := by
  have h : 0 < Δ₀ ∧ 0 ≤ q₀ ∧ q₀ ≤ Δ₀ ∧ 1 ≤ m := ⟨hΔ, hq0, hqΔ, hm⟩
  have hsp := Classical.choose_spec (exists_abs_sub_poly_small hΔ hq0 hqΔ hm)
  have heq : smallBinPoly m Δ₀ q₀ =
      Classical.choose (exists_abs_sub_poly_small hΔ hq0 hqΔ hm) := by
    simp [smallBinPoly, h]
  rw [heq]
  exact hsp

theorem unitAbsPoly_spec {m : ℕ} (hm : 1 ≤ m) :
    (unitAbsPoly m).natDegree ≤ m ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |(|t|) - (unitAbsPoly m).eval t| ≤ 16 / (m : ℝ)) ∧
      (∀ j : ℕ, |(unitAbsPoly m).coeff j| ≤ 3 * (3 : ℝ) ^ m) := by
  have hsp := Classical.choose_spec (exists_abs_poly_unit hm)
  have heq : unitAbsPoly m = Classical.choose (exists_abs_poly_unit hm) := by
    simp [unitAbsPoly, hm]
  rw [heq]
  exact hsp

/-- Small-bin (`q₀ ≤ Δ₀`) Poissonized polynomial/empirical hybrid estimator. -/
noncomputable def smallBinEst (k m : ℕ) (lam Δ₀ q₀ : ℝ) (y z : ℕ) : ℝ :=
  if (y : ℝ) ≤ 3 * lam * Δ₀ then
    clamp ((k : ℝ) * Δ₀)
      (∑ j ∈ Finset.range (m + 1),
        (smallBinPoly m Δ₀ q₀).coeff j * shiftedDescEst lam 0 j z)
  else |(z : ℝ) / lam - q₀|

theorem smallBinEst_def (k m : ℕ) (lam Δ₀ q₀ : ℝ) (y z : ℕ) :
    smallBinEst k m lam Δ₀ q₀ y z =
      if (y : ℝ) ≤ 3 * lam * Δ₀ then
        clamp ((k : ℝ) * Δ₀)
          (∑ j ∈ Finset.range (m + 1),
            (smallBinPoly m Δ₀ q₀).coeff j * shiftedDescEst lam 0 j z)
      else |(z : ℝ) / lam - q₀| := by
  unfold smallBinEst; rfl

/-- Large-bin (`Δ₀ < q₀`) Poissonized polynomial/empirical hybrid estimator. -/
noncomputable def largeBinEst (k m : ℕ) (lam w q₀ : ℝ) (y z : ℕ) : ℝ :=
  if |(y : ℝ) / lam - q₀| ≤ w / 2 then
    clamp ((k : ℝ) * w)
      (∑ j ∈ Finset.range (m + 1),
        (w * (unitAbsPoly m).coeff j * (w⁻¹) ^ j) * shiftedDescEst lam q₀ j z)
  else |(z : ℝ) / lam - q₀|

theorem largeBinEst_def (k m : ℕ) (lam w q₀ : ℝ) (y z : ℕ) :
    largeBinEst k m lam w q₀ y z =
      if |(y : ℝ) / lam - q₀| ≤ w / 2 then
        clamp ((k : ℝ) * w)
          (∑ j ∈ Finset.range (m + 1),
            (w * (unitAbsPoly m).coeff j * (w⁻¹) ^ j) * shiftedDescEst lam q₀ j z)
      else |(z : ℝ) / lam - q₀| := by
  unfold largeBinEst; rfl

/-- Per-bin hybrid estimator dispatching between small-bin and large-bin regimes at `q₀ ≤ Δ₀`. -/
noncomputable def binEst (k m : ℕ) (lam Δ₀ q₀ : ℝ) (y z : ℕ) : ℝ :=
  if q₀ ≤ Δ₀ then smallBinEst k m lam Δ₀ q₀ y z
  else largeBinEst k m lam (60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam)) q₀ y z

theorem binEst_def (k m : ℕ) (lam Δ₀ q₀ : ℝ) (y z : ℕ) :
    binEst k m lam Δ₀ q₀ y z =
      if q₀ ≤ Δ₀ then smallBinEst k m lam Δ₀ q₀ y z
      else largeBinEst k m lam (60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam)) q₀ y z := by
  unfold binEst; rfl

end BinEstimatorDefs

section PoissonChernoffWrappers

theorem poisson_tsum_one {lam : ℝ} (h0 : 0 ≤ lam) :
    ∑' Z : ℕ, (poissonPMF lam h0 Z).toReal = 1 := by
  have h1 : (∑' Z : ℕ, (poissonPMF lam h0 Z).toReal) =
      (∑' Z : ℕ, poissonPMF lam h0 Z).toReal :=
    (ENNReal.tsum_toReal_eq fun Z ↦ (poissonPMF lam h0).apply_ne_top Z).symm
  rw [h1, (poissonPMF lam h0).tsum_coe, ENNReal.toReal_one]

theorem poisson_summable_one {lam : ℝ} (h0 : 0 ≤ lam) :
    Summable (fun Z : ℕ ↦ (poissonPMF lam h0 Z).toReal) :=
  ENNReal.summable_toReal (by rw [(poissonPMF lam h0).tsum_coe]; exact ENNReal.one_ne_top)

theorem poisson_event_prob {lam : ℝ} (h0 : 0 ≤ lam) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    ((poissonPMF lam h0).toOuterMeasure S).toReal =
      ∑' Y : ℕ, (if Y ∈ S then (1 : ℝ) else 0) * (poissonPMF lam h0 Y).toReal := by
  have hne : ∀ Y : ℕ, S.indicator (poissonPMF lam h0) Y ≠ ⊤ := fun Y ↦ by
    by_cases hY : Y ∈ S
    · simpa [hY] using (poissonPMF lam h0).apply_ne_top Y
    · simp [hY]
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun Y ↦ ?_
  by_cases hY : Y ∈ S <;> simp [hY]

theorem poisson_two_sided_union_le {lam : ℝ} (hlam : 0 ≤ lam) (A B : Set ℕ) :
    ((poissonPMF lam hlam).toOuterMeasure (A ∪ B)).toReal ≤
      ((poissonPMF lam hlam).toOuterMeasure A).toReal +
        ((poissonPMF lam hlam).toOuterMeasure B).toReal := by
  have hle : (poissonPMF lam hlam).toOuterMeasure (A ∪ B) ≤
      (poissonPMF lam hlam).toOuterMeasure A + (poissonPMF lam hlam).toOuterMeasure B :=
    MeasureTheory.measure_union_le A B
  have hneA : (poissonPMF lam hlam).toOuterMeasure A ≠ ⊤ := by
    have := (poissonPMF lam hlam).tsum_coe
    rw [PMF.toOuterMeasure_apply]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (by calc ∑' n, A.indicator (poissonPMF lam hlam) n ≤ ∑' n, poissonPMF lam hlam n :=
            tsum_le_tsum (fun n ↦ Set.indicator_le_self _ _ _)
          _ = 1 := this)
  have hneB : (poissonPMF lam hlam).toOuterMeasure B ≠ ⊤ := by
    have := (poissonPMF lam hlam).tsum_coe
    rw [PMF.toOuterMeasure_apply]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (by calc ∑' n, B.indicator (poissonPMF lam hlam) n ≤ ∑' n, poissonPMF lam hlam n :=
            tsum_le_tsum (fun n ↦ Set.indicator_le_self _ _ _)
          _ = 1 := this)
  calc ((poissonPMF lam hlam).toOuterMeasure (A ∪ B)).toReal
      ≤ ((poissonPMF lam hlam).toOuterMeasure A +
          (poissonPMF lam hlam).toOuterMeasure B).toReal :=
        (ENNReal.toReal_le_toReal (by
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hneA, hneB⟩) hle)
          (ENNReal.add_ne_top.mpr ⟨hneA, hneB⟩)).mpr hle
    _ = ((poissonPMF lam hlam).toOuterMeasure A).toReal +
          ((poissonPMF lam hlam).toOuterMeasure B).toReal := ENNReal.toReal_add hneA hneB

theorem poisson_upper_tail_dispatch {mu t : ℝ} (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    ((poissonPMF mu hmu).toOuterMeasure {n : ℕ | mu + t ≤ (n : ℝ)}).toReal ≤
      if t ≤ 2 * mu then Real.exp (-2 * t ^ 2 / (9 * mu)) else Real.exp (-t / 4) := by
  by_cases ht2 : t ≤ 2 * mu
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht2)]
    by_cases hmu0 : mu = 0
    · subst hmu0
      have ht0 : t = 0 := by linarith
      subst ht0
      simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, Real.exp_zero]
      have hts : (poissonPMF 0 le_rfl).toOuterMeasure {n : ℕ | (0 : ℝ) ≤ (n : ℝ)} ≤ 1 := by
        rw [PMF.toOuterMeasure_apply, ← (poissonPMF 0 le_rfl).tsum_coe]
        exact tsum_le_tsum (fun n ↦ Set.indicator_le_self _ _ _)
      have h1 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hts)
        ENNReal.one_ne_top).mpr hts
      simpa using h1
    · exact poissonPMF_upper_tail_le_of_le (lt_of_le_of_ne hmu (Ne.symm hmu0)) ht ht2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ht2)]
    push Not at ht2
    exact poissonPMF_upper_tail_le_of_ge hmu ht2.le

theorem poisson_subset_toReal_le {lam : ℝ} (hlam : 0 ≤ lam) {A B : Set ℕ} (hAB : A ⊆ B) :
    ((poissonPMF lam hlam).toOuterMeasure A).toReal ≤
      ((poissonPMF lam hlam).toOuterMeasure B).toReal := by
  have hle : (poissonPMF lam hlam).toOuterMeasure A ≤ (poissonPMF lam hlam).toOuterMeasure B :=
    MeasureTheory.OuterMeasure.mono _ hAB
  have hneB : (poissonPMF lam hlam).toOuterMeasure B ≠ ⊤ := by
    have := (poissonPMF lam hlam).tsum_coe
    rw [PMF.toOuterMeasure_apply]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (by calc ∑' n, B.indicator (poissonPMF lam hlam) n ≤ ∑' n, poissonPMF lam hlam n :=
            tsum_le_tsum (fun n ↦ Set.indicator_le_self _ _ _)
          _ = 1 := this)
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hneB hle) hneB).mpr hle

theorem small_S_compl_prob_le {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam p Δ₀ : ℝ}
    (hlam : 0 < lam) (hp0 : 0 ≤ p) (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam)
    (hp : p ≤ 2 * Δ₀) :
    ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Y : ℕ | 3 * lam * Δ₀ < (Y : ℝ)}).toReal ≤ ((k : ℝ) ^ 40)⁻¹ := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hlamΔ : lam * Δ₀ = 14400 * Real.log (k : ℝ) := by
    rw [hΔ, mul_div_cancel₀ _ hlam.ne']
  have hsub : {Y : ℕ | 3 * lam * Δ₀ < (Y : ℝ)} ⊆
      {Y : ℕ | lam * p + (3 * lam * Δ₀ - lam * p) ≤ (Y : ℝ)} := by
    intro Y hY; simp only [Set.mem_ofPred_eq] at hY ⊢; linarith
  have htail := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub).trans
    (poisson_upper_tail_dispatch (mul_nonneg hlam.le hp0) (t := 3 * lam * Δ₀ - lam * p)
      (by nlinarith [hlamΔ]))
  have hexp_le : Real.exp (-40 * Real.log (k : ℝ)) = ((k : ℝ) ^ 40)⁻¹ := by
    simpa using exp_neg_mul_log_eq_inv_pow hk 40
  rw [← hexp_le]
  refine htail.trans ?_
  split_ifs with ht2
  · refine Real.exp_le_exp.mpr ?_
    have hp_pos : 0 < lam * p := by
      have h1 : lam * Δ₀ ≤ 3 * lam * Δ₀ - lam * p := by nlinarith
      nlinarith
    have ht_ge : lam * Δ₀ ≤ 3 * lam * Δ₀ - lam * p := by nlinarith
    have hnum : 2 * (lam * Δ₀) ^ 2 ≤ 2 * (3 * lam * Δ₀ - lam * p) ^ 2 := by
      gcongr; linarith
    have hden : 9 * (lam * p) ≤ 18 * (lam * Δ₀) := by nlinarith
    have hdiv : 2 * (lam * Δ₀) ^ 2 / (18 * (lam * Δ₀)) ≤
        2 * (3 * lam * Δ₀ - lam * p) ^ 2 / (9 * (lam * p)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hsimp : 2 * (lam * Δ₀) ^ 2 / (18 * (lam * Δ₀)) = lam * Δ₀ / 9 := by
      have hne : lam * Δ₀ ≠ 0 := by nlinarith
      field_simp; ring
    have hneg : -2 * (3 * lam * Δ₀ - lam * p) ^ 2 / (9 * (lam * p)) =
        -(2 * (3 * lam * Δ₀ - lam * p) ^ 2 / (9 * (lam * p))) := by ring
    linarith [hsimp, hdiv, hlamΔ, hneg]
  · refine Real.exp_le_exp.mpr ?_
    linarith [hlamΔ]

theorem small_S_mem_prob_le {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam p Δ₀ : ℝ}
    (hlam : 0 < lam) (hp0 : 0 ≤ p) (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam)
    (hp : 4 * Δ₀ < p) :
    ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Y : ℕ | (Y : ℝ) ≤ 3 * lam * Δ₀}).toReal ≤
      ((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 256) * lam * p) := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hlamΔ : lam * Δ₀ = 14400 * Real.log (k : ℝ) := by
    rw [hΔ, mul_div_cancel₀ _ hlam.ne']
  have hlp_pos : 0 < lam * p := by nlinarith
  have ht_pos : 0 ≤ lam * p - 3 * lam * Δ₀ := by nlinarith
  have hsub : {Y : ℕ | (Y : ℝ) ≤ 3 * lam * Δ₀} ⊆
      {Y : ℕ | (Y : ℝ) ≤ lam * p - (lam * p - 3 * lam * Δ₀)} := by
    intro Y hY; simp only [Set.mem_ofPred_eq] at hY ⊢; linarith
  have htail := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub).trans
    (poissonPMF_lower_tail_le hlp_pos ht_pos)
  have hexp40 : ((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 256) * lam * p) =
      Real.exp (-40 * Real.log (k : ℝ) - (3 / 256) * lam * p) := by
    rw [← exp_neg_mul_log_eq_inv_pow hk 40, ← Real.exp_add]
    congr 1; ring
  rw [hexp40]
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have ht_ge : lam * p / 4 ≤ lam * p - 3 * lam * Δ₀ := by nlinarith
  have hnum : 3 * (lam * p / 4) ^ 2 ≤ 3 * (lam * p - 3 * lam * Δ₀) ^ 2 := by gcongr
  have hdiv : (3 / 128) * (lam * p) ≤ 3 * (lam * p - 3 * lam * Δ₀) ^ 2 / (8 * (lam * p)) := by
    have h1 : (3 / 128) * (lam * p) = 3 * (lam * p / 4) ^ 2 / (8 * (lam * p)) := by
      have := hlp_pos.ne'
      field_simp; ring
    rw [h1]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have h40 : 40 * Real.log (k : ℝ) ≤ (3 / 256) * lam * p := by nlinarith
  have hneg : -3 * (lam * p - 3 * lam * Δ₀) ^ 2 / (8 * (lam * p)) =
      -(3 * (lam * p - 3 * lam * Δ₀) ^ 2 / (8 * (lam * p))) := by ring
  linarith

theorem small_emp_flip_prob_le {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam p q₀ Δ₀ : ℝ}
    (hlam : 0 < lam) (hp0 : 0 ≤ p) (hqΔ : q₀ ≤ Δ₀)
    (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam) (hp : 2 * Δ₀ < p) :
    ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Z : ℕ | (Z : ℝ) ≤ lam * q₀}).toReal ≤ ((k : ℝ) ^ 40)⁻¹ := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hlamΔ : lam * Δ₀ = 14400 * Real.log (k : ℝ) := by
    rw [hΔ, mul_div_cancel₀ _ hlam.ne']
  have hlp_pos : 0 < lam * p := by nlinarith
  have ht_pos : 0 ≤ lam * p - lam * q₀ := by nlinarith
  have hsub : {Z : ℕ | (Z : ℝ) ≤ lam * q₀} ⊆
      {Z : ℕ | (Z : ℝ) ≤ lam * p - (lam * p - lam * q₀)} := by
    intro Z hZ; simp only [Set.mem_ofPred_eq] at hZ ⊢; linarith
  have htail := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub).trans
    (poissonPMF_lower_tail_le hlp_pos ht_pos)
  rw [← exp_neg_mul_log_eq_inv_pow hk 40]
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have ht_ge : lam * p / 2 ≤ lam * p - lam * q₀ := by nlinarith
  have hnum : 3 * (lam * p / 2) ^ 2 ≤ 3 * (lam * p - lam * q₀) ^ 2 := by gcongr
  have hdiv : (3 / 32) * (lam * p) ≤ 3 * (lam * p - lam * q₀) ^ 2 / (8 * (lam * p)) := by
    have h1 : (3 / 32) * (lam * p) = 3 * (lam * p / 2) ^ 2 / (8 * (lam * p)) := by
      have := hlp_pos.ne'
      field_simp; ring
    rw [h1]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hlp_ge : 2 * (lam * Δ₀) ≤ lam * p := by nlinarith
  have hneg : -3 * (lam * p - lam * q₀) ^ 2 / (8 * (lam * p)) =
      -(3 * (lam * p - lam * q₀) ^ 2 / (8 * (lam * p))) := by ring
  linarith

theorem w_sq_eq {k : ℕ} {lam q₀ w : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q₀)
    (_hk0 : 0 ≤ Real.log (k : ℝ))
    (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam)) :
    w ^ 2 = 3600 * q₀ * Real.log (k : ℝ) / lam := by
  rw [hw, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem w_lt_half_q {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam q₀ Δ₀ w : ℝ} (hlam : 0 < lam)
    (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam) (hqΔ : Δ₀ < q₀)
    (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam)) :
    w < q₀ / 2 := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ]; positivity
  have hq_pos : 0 < q₀ := hΔ_pos.trans hqΔ
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hw2 := w_sq_eq hlam hq_pos.le (by linarith) hw
  have hsq : w ^ 2 < (q₀ / 2) ^ 2 := by
    have hmul : 14400 * Real.log (k : ℝ) < lam * q₀ := by
      rw [hΔ, div_lt_iff₀ hlam] at hqΔ; linarith
    have h1 : 3600 * q₀ * Real.log (k : ℝ) / lam < q₀ ^ 2 / 4 := by
      rw [div_lt_div_iff₀ hlam (by norm_num)]
      nlinarith
    linarith [hw2, show (q₀ / 2) ^ 2 = q₀ ^ 2 / 4 by ring]
  nlinarith

theorem lam_w_ge_log {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam q₀ Δ₀ w : ℝ} (hlam : 0 < lam)
    (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam) (hqΔ : Δ₀ < q₀)
    (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam)) :
    7200 * Real.log (k : ℝ) ≤ lam * w := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ]; positivity
  have hq_pos : 0 < q₀ := hΔ_pos.trans hqΔ
  have hw2 := w_sq_eq hlam hq_pos.le (by linarith) hw
  have h1 : (7200 * Real.log (k : ℝ)) ^ 2 ≤ (lam * w) ^ 2 := by
    have hmul : 14400 * Real.log (k : ℝ) ≤ lam * q₀ := by
      rw [hΔ, div_lt_iff₀ hlam] at hqΔ; linarith
    have hw_mul : (lam * w) ^ 2 = 3600 * (lam * q₀) * Real.log (k : ℝ) := by
      rw [mul_pow, hw2]
      have := hlam.ne'
      field_simp
    rw [hw_mul]
    nlinarith
  have hw0 : 0 ≤ lam * w := by rw [hw]; positivity
  nlinarith

theorem large_S_compl_prob_le {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam p q₀ Δ₀ w : ℝ}
    (hlam : 0 < lam) (hp0 : 0 ≤ p) (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam)
    (hqΔ : Δ₀ < q₀) (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam))
    (hpq : |p - q₀| ≤ w / 4) :
    ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Y : ℕ | w / 2 < |(Y : ℝ) / lam - q₀|}).toReal ≤ 2 * ((k : ℝ) ^ 40)⁻¹ := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ]; positivity
  have hq_pos : 0 < q₀ := hΔ_pos.trans hqΔ
  have hw_lt : w < q₀ / 2 := w_lt_half_q hk hlam hΔ hqΔ hw
  have hw2 := w_sq_eq hlam hq_pos.le (by linarith) hw
  have hlamw := lam_w_ge_log hk hlam hΔ hqΔ hw
  have hp_le : p ≤ 9 * q₀ / 8 := by linarith [(abs_le.mp hpq).2]
  have hp_pos : 0 < p := by linarith [(abs_le.mp hpq).1]
  have hsub : {Y : ℕ | w / 2 < |(Y : ℝ) / lam - q₀|} ⊆
      {Y : ℕ | lam * (q₀ + w / 2) ≤ (Y : ℝ)} ∪ {Y : ℕ | (Y : ℝ) ≤ lam * (q₀ - w / 2)} := by
    intro Y hY
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hY ⊢
    rcases lt_abs.mp hY with h1 | h2
    · left; rw [lt_sub_iff_add_lt, lt_div_iff₀ hlam] at h1; linarith
    · right
      have h2' : (Y : ℝ) / lam < q₀ - w / 2 := by linarith
      rw [div_lt_iff₀ hlam] at h2'
      linarith
  have hunion := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub).trans
    (poisson_two_sided_union_le (mul_nonneg hlam.le hp0) _ _)
  have hup : ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Y : ℕ | lam * (q₀ + w / 2) ≤ (Y : ℝ)}).toReal ≤ ((k : ℝ) ^ 40)⁻¹ := by
    set t := lam * (q₀ + w / 2) - lam * p
    have ht_ge : lam * w / 4 ≤ t := by
      dsimp only [t]; nlinarith [(abs_le.mp hpq).2]
    have hsub1 : {Y : ℕ | lam * (q₀ + w / 2) ≤ (Y : ℝ)} ⊆
        {Y : ℕ | lam * p + t ≤ (Y : ℝ)} := by
      intro Y hY; simp only [Set.mem_ofPred_eq] at hY ⊢; dsimp only [t]; linarith
    have hd := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub1).trans
      (poisson_upper_tail_dispatch (mul_nonneg hlam.le hp0) (by linarith))
    rw [← exp_neg_mul_log_eq_inv_pow hk 40]
    refine hd.trans ?_
    split_ifs with ht2
    · refine Real.exp_le_exp.mpr ?_
      have hnum : 2 * (lam * w / 4) ^ 2 ≤ 2 * t ^ 2 := by gcongr; linarith
      have hden : 9 * (lam * p) ≤ 9 * (9 / 8 * lam * q₀) := by nlinarith
      have hdiv : 2 * (lam * w / 4) ^ 2 / (9 * (9 / 8 * lam * q₀)) ≤
          2 * t ^ 2 / (9 * (lam * p)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have h44 : (40 : ℝ) * Real.log (k : ℝ) ≤
          2 * (lam * w / 4) ^ 2 / (9 * (9 / 8 * lam * q₀)) := by
        have heq : 2 * (lam * w / 4) ^ 2 / (9 * (9 / 8 * lam * q₀)) =
            400 / 9 * Real.log (k : ℝ) := by
          have hlam_ne : lam ≠ 0 := hlam.ne'
          have hq_ne : q₀ ≠ 0 := hq_pos.ne'
          calc 2 * (lam * w / 4) ^ 2 / (9 * (9 / 8 * lam * q₀))
              = lam ^ 2 * w ^ 2 / (81 * lam * q₀) := by ring
            _ = lam ^ 2 * (3600 * q₀ * Real.log (k : ℝ) / lam) / (81 * lam * q₀) := by rw [hw2]
            _ = 400 / 9 * Real.log (k : ℝ) := by field_simp; ring
        rw [heq]; linarith
      have hneg : -2 * t ^ 2 / (9 * (lam * p)) = -(2 * t ^ 2 / (9 * (lam * p))) := by ring
      linarith
    · refine Real.exp_le_exp.mpr ?_
      linarith
  have hlo : ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Y : ℕ | (Y : ℝ) ≤ lam * (q₀ - w / 2)}).toReal ≤ ((k : ℝ) ^ 40)⁻¹ := by
    set t := lam * p - lam * (q₀ - w / 2)
    have ht_ge : lam * w / 4 ≤ t := by
      dsimp only [t]; nlinarith [(abs_le.mp hpq).1]
    have hsub2 : {Y : ℕ | (Y : ℝ) ≤ lam * (q₀ - w / 2)} ⊆
        {Y : ℕ | (Y : ℝ) ≤ lam * p - t} := by
      intro Y hY; simp only [Set.mem_ofPred_eq] at hY ⊢; dsimp only [t]; linarith
    have hd := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub2).trans
      (poissonPMF_lower_tail_le (mul_pos hlam hp_pos) (by linarith))
    rw [← exp_neg_mul_log_eq_inv_pow hk 40]
    refine hd.trans (Real.exp_le_exp.mpr ?_)
    have hnum : 3 * (lam * w / 4) ^ 2 ≤ 3 * t ^ 2 := by gcongr; linarith
    have hden : 8 * (lam * p) ≤ 8 * (9 / 8 * lam * q₀) := by nlinarith
    have hdiv : 3 * (lam * w / 4) ^ 2 / (8 * (9 / 8 * lam * q₀)) ≤
        3 * t ^ 2 / (8 * (lam * p)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have h75 : (40 : ℝ) * Real.log (k : ℝ) ≤ 3 * (lam * w / 4) ^ 2 / (8 * (9 / 8 * lam * q₀)) := by
      have heq : 3 * (lam * w / 4) ^ 2 / (8 * (9 / 8 * lam * q₀)) =
          75 * Real.log (k : ℝ) := by
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have hq_ne : q₀ ≠ 0 := hq_pos.ne'
        calc 3 * (lam * w / 4) ^ 2 / (8 * (9 / 8 * lam * q₀))
            = 3 * lam ^ 2 * w ^ 2 / (144 * lam * q₀) := by ring
          _ = 3 * lam ^ 2 * (3600 * q₀ * Real.log (k : ℝ) / lam) / (144 * lam * q₀) := by rw [hw2]
          _ = 75 * Real.log (k : ℝ) := by field_simp; ring
      rw [heq]; linarith
    have hneg : -3 * t ^ 2 / (8 * (lam * p)) = -(3 * t ^ 2 / (8 * (lam * p))) := by ring
    linarith
  linarith

theorem large_S_mem_prob_le {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam p q₀ Δ₀ w : ℝ}
    (hlam : 0 < lam) (hp0 : 0 ≤ p) (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam)
    (hqΔ : Δ₀ < q₀) (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam))
    (hpq : w < |p - q₀|) :
    ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2}).toReal ≤ 2 * ((k : ℝ) ^ 40)⁻¹ := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ]; positivity
  have hq_pos : 0 < q₀ := hΔ_pos.trans hqΔ
  have hw_pos : 0 ≤ w := by rw [hw]; positivity
  have hw_lt : w < q₀ / 2 := w_lt_half_q hk hlam hΔ hqΔ hw
  have hw2 := w_sq_eq hlam hq_pos.le (by linarith) hw
  have hlamw := lam_w_ge_log hk hlam hΔ hqΔ hw
  have hlamΔ : lam * Δ₀ = 14400 * Real.log (k : ℝ) := by rw [hΔ, mul_div_cancel₀ _ hlam.ne']
  have hk_pos : (0 : ℝ) ≤ ((k : ℝ) ^ 40)⁻¹ := by positivity
  rcases lt_abs.mp hpq with hgt | hlt
  · have hp_pos : 0 < p := by linarith
    have hsub : {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2} ⊆
        {Y : ℕ | (Y : ℝ) ≤ lam * (q₀ + w / 2)} := by
      intro Y hY; simp only [Set.mem_ofPred_eq] at hY ⊢
      have := (abs_le.mp hY).2
      rw [sub_le_iff_le_add, div_le_iff₀ hlam] at this
      linarith
    set t := lam * p - lam * (q₀ + w / 2)
    have ht_ge1 : lam * w / 2 ≤ t := by dsimp only [t]; nlinarith
    have hsub' : {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2} ⊆
        {Y : ℕ | (Y : ℝ) ≤ lam * p - t} := by
      intro Y hY; have := hsub hY; simp only [Set.mem_ofPred_eq] at this ⊢
      dsimp only [t]; linarith
    have hd := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub').trans
      (poissonPMF_lower_tail_le (mul_pos hlam hp_pos) (by linarith))
    have hle_k40 : Real.exp (-3 * t ^ 2 / (8 * (lam * p))) ≤ ((k : ℝ) ^ 40)⁻¹ := by
      rw [← exp_neg_mul_log_eq_inv_pow hk 40]
      refine Real.exp_le_exp.mpr ?_
      by_cases hp2q : p ≤ 2 * q₀
      · have hnum : 3 * (lam * w / 2) ^ 2 ≤ 3 * t ^ 2 := by gcongr
        have hden : 8 * (lam * p) ≤ 16 * (lam * q₀) := by nlinarith
        have hdiv : 3 * (lam * w / 2) ^ 2 / (16 * (lam * q₀)) ≤
            3 * t ^ 2 / (8 * (lam * p)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        have heq : 3 * (lam * w / 2) ^ 2 / (16 * (lam * q₀)) = (675 / 4) * Real.log (k : ℝ) := by
          have hlam_ne : lam ≠ 0 := hlam.ne'
          have hq_ne : q₀ ≠ 0 := hq_pos.ne'
          calc 3 * (lam * w / 2) ^ 2 / (16 * (lam * q₀))
              = 3 * lam ^ 2 * w ^ 2 / (64 * lam * q₀) := by ring
            _ = 3 * lam ^ 2 * (3600 * q₀ * Real.log (k : ℝ) / lam) / (64 * lam * q₀) := by rw [hw2]
            _ = (675 / 4) * Real.log (k : ℝ) := by field_simp; ring
        have hneg : -3 * t ^ 2 / (8 * (lam * p)) = -(3 * t ^ 2 / (8 * (lam * p))) := by ring
        linarith
      · push Not at hp2q
        have ht_ge2 : (3 / 8) * (lam * p) ≤ t := by dsimp only [t]; nlinarith
        have hnum : 3 * ((3 / 8) * (lam * p)) ^ 2 ≤ 3 * t ^ 2 := by gcongr
        have hdiv : (27 / 512) * (lam * p) ≤ 3 * t ^ 2 / (8 * (lam * p)) := by
          have h1 : (27 / 512) * (lam * p) =
              3 * ((3 / 8) * (lam * p)) ^ 2 / (8 * (lam * p)) := by
            have := (mul_pos hlam hp_pos).ne'
            field_simp; ring
          rw [h1]
          exact div_le_div_of_nonneg_right hnum (by positivity)
        have h40 : 40 * Real.log (k : ℝ) ≤ (27 / 512) * (lam * p) := by nlinarith
        have hneg : -3 * t ^ 2 / (8 * (lam * p)) = -(3 * t ^ 2 / (8 * (lam * p))) := by ring
        linarith
    linarith [hd, hle_k40]
  · have hp_lt : p < q₀ - w := by linarith
    have hsub : {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2} ⊆
        {Y : ℕ | lam * (q₀ - w / 2) ≤ (Y : ℝ)} := by
      intro Y hY; simp only [Set.mem_ofPred_eq] at hY ⊢
      have := (abs_le.mp hY).1
      rw [le_sub_iff_add_le, le_div_iff₀ hlam] at this
      linarith
    set t := lam * (q₀ - w / 2) - lam * p
    have ht_ge : lam * w / 2 ≤ t := by dsimp only [t]; nlinarith
    have hsub' : {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2} ⊆
        {Y : ℕ | lam * p + t ≤ (Y : ℝ)} := by
      intro Y hY; have := hsub hY; simp only [Set.mem_ofPred_eq] at this ⊢
      dsimp only [t]; linarith
    have hd := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub').trans
      (poisson_upper_tail_dispatch (mul_nonneg hlam.le hp0) (by linarith))
    have hle_k40 : (if t ≤ 2 * (lam * p) then Real.exp (-2 * t ^ 2 / (9 * (lam * p)))
        else Real.exp (-t / 4)) ≤ ((k : ℝ) ^ 40)⁻¹ := by
      rw [← exp_neg_mul_log_eq_inv_pow hk 40]
      split_ifs with ht2
      · refine Real.exp_le_exp.mpr ?_
        have hp_pos : 0 < lam * p := by nlinarith
        have hnum : 2 * (lam * w / 2) ^ 2 ≤ 2 * t ^ 2 := by gcongr
        have hden : 9 * (lam * p) ≤ 9 * (lam * q₀) := by nlinarith
        have hdiv : 2 * (lam * w / 2) ^ 2 / (9 * (lam * q₀)) ≤ 2 * t ^ 2 / (9 * (lam * p)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        have heq : 2 * (lam * w / 2) ^ 2 / (9 * (lam * q₀)) = 200 * Real.log (k : ℝ) := by
          have hlam_ne : lam ≠ 0 := hlam.ne'
          have hq_ne : q₀ ≠ 0 := hq_pos.ne'
          calc 2 * (lam * w / 2) ^ 2 / (9 * (lam * q₀))
              = lam ^ 2 * w ^ 2 / (18 * lam * q₀) := by ring
            _ = lam ^ 2 * (3600 * q₀ * Real.log (k : ℝ) / lam) / (18 * lam * q₀) := by rw [hw2]
            _ = 200 * Real.log (k : ℝ) := by field_simp; ring
        have hneg : -2 * t ^ 2 / (9 * (lam * p)) = -(2 * t ^ 2 / (9 * (lam * p))) := by ring
        linarith
      · refine Real.exp_le_exp.mpr ?_
        linarith
    linarith [hd, hle_k40]

private lemma large_bin_params {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam q₀ Δ₀ w : ℝ}
    (hlam : 0 < lam) (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam) (hqΔ : Δ₀ < q₀)
    (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam)) :
    103 < Real.log (k : ℝ) ∧ 0 < Δ₀ ∧ 0 < q₀ ∧ 0 < w ∧ w < q₀ / 2 ∧
      w ^ 2 = 3600 * q₀ * Real.log (k : ℝ) / lam ∧
      7200 * Real.log (k : ℝ) ≤ lam * w ∧ lam * Δ₀ = 14400 * Real.log (k : ℝ) := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ]; positivity
  have hq_pos : 0 < q₀ := hΔ_pos.trans hqΔ
  have hw_pos : 0 < w := by rw [hw]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨h103, hΔ_pos, hq_pos, hw_pos, w_lt_half_q hk hlam hΔ hqΔ hw,
    w_sq_eq hlam hq_pos.le (by linarith) hw, lam_w_ge_log hk hlam hΔ hqΔ hw, ?_⟩
  rw [hΔ, mul_div_cancel₀ _ hlam.ne']

private lemma large_S_mem_mul_diff_gt {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam p q₀ Δ₀ w : ℝ}
    (hlam : 0 < lam) (hp0 : 0 ≤ p) (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam)
    (hqΔ : Δ₀ < q₀) (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam))
    (hgt : 2 * w < p - q₀) :
    let α := ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2}).toReal
    α * |p - q₀| ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)) ∧
    α * |p - q₀| ^ 2 ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2) := by
  intro α
  rcases large_bin_params hk hlam hΔ hqΔ hw with
    ⟨h103, hΔ_pos, hq_pos, hw_pos, hw_lt, hw2, hlamw, hlamΔ⟩
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  focus
      have hp_pos : 0 < p := by linarith
      have habs : |p - q₀| = p - q₀ := abs_of_pos (by linarith)
      have hsub : {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2} ⊆
          {Y : ℕ | (Y : ℝ) ≤ lam * (q₀ + w / 2)} := by
        intro Y hY; simp only [Set.mem_ofPred_eq] at hY ⊢
        have := (abs_le.mp hY).2
        rw [sub_le_iff_le_add, div_le_iff₀ hlam] at this
        linarith
      set t := lam * p - lam * (q₀ + w / 2)
      have ht_ge : (3 / 4) * (lam * (p - q₀)) ≤ t := by dsimp only [t]; nlinarith
      have hsub' : {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2} ⊆
          {Y : ℕ | (Y : ℝ) ≤ lam * p - t} := by
        intro Y hY; have := hsub hY; simp only [Set.mem_ofPred_eq] at this ⊢
        dsimp only [t]; linarith
      have hd := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub').trans
        (poissonPMF_lower_tail_le (mul_pos hlam hp_pos) (by nlinarith))
      by_cases hp2q : p ≤ 2 * q₀
      · set u := (p - q₀) / w
        have hu2 : 2 < u := (lt_div_iff₀ hw_pos).mpr (by linarith)
        have hwu : w * u = p - q₀ := mul_div_cancel₀ _ hw_pos.ne'
        have hexp : α ≤ ((k : ℝ) ^ 40)⁻¹ * Real.exp (-u) := by
          rw [← exp_neg_mul_log_eq_inv_pow hk 40, ← Real.exp_add]
          refine hd.trans (Real.exp_le_exp.mpr ?_)
          have hnum : 3 * ((3 / 4) * (lam * (p - q₀))) ^ 2 ≤ 3 * t ^ 2 := by gcongr; nlinarith
          have hden : 8 * (lam * p) ≤ 16 * (lam * q₀) := by nlinarith
          have hdiv : 3 * ((3 / 4) * (lam * (p - q₀))) ^ 2 / (16 * (lam * q₀)) ≤
              3 * t ^ 2 / (8 * (lam * p)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
          have heq : 3 * ((3 / 4) * (lam * (p - q₀))) ^ 2 / (16 * (lam * q₀)) =
              (12150 / 32) * u ^ 2 * Real.log (k : ℝ) := by
            have hlam_ne : lam ≠ 0 := hlam.ne'
            have hq_ne : q₀ ≠ 0 := hq_pos.ne'
            calc 3 * ((3 / 4) * (lam * (p - q₀))) ^ 2 / (16 * (lam * q₀))
                = 27 * lam ^ 2 * (w * u) ^ 2 / (256 * lam * q₀) := by rw [hwu]; ring
              _ = 27 * lam ^ 2 * (w ^ 2 * u ^ 2) / (256 * lam * q₀) := by ring
              _ = 27 * lam ^ 2 * ((3600 * q₀ * Real.log (k : ℝ) / lam) * u ^ 2) /
                    (256 * lam * q₀) := by rw [hw2]
              _ = (12150 / 32) * u ^ 2 * Real.log (k : ℝ) := by field_simp; ring
          have hu4 : 4 ≤ u ^ 2 := by nlinarith
          have hu_le : u ≤ u ^ 2 := by nlinarith
          have h1 : 40 * Real.log (k : ℝ) ≤ 10 * (u ^ 2 * Real.log (k : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hu4 (show 0 ≤ Real.log (k : ℝ) by linarith)
            linarith
          have h2 : u ≤ u ^ 2 * Real.log (k : ℝ) := by
            calc u ≤ u ^ 2 := hu_le
              _ = u ^ 2 * 1 := (mul_one _).symm
              _ ≤ u ^ 2 * Real.log (k : ℝ) := by gcongr; linarith
          have hneg : -3 * t ^ 2 / (8 * (lam * p)) = -(3 * t ^ 2 / (8 * (lam * p))) := by ring
          linarith
        have hm1 : u * Real.exp (-u) ≤ 1 := by
          simpa using mul_exp_neg_le zero_lt_one (by linarith : 0 ≤ u)
        have hm2 : u ^ 2 * Real.exp (-u) ≤ 2 := by
          simpa using sq_mul_exp_neg_le zero_lt_one (by linarith : 0 ≤ u)
        rw [habs, ← hwu]
        constructor
        · calc α * (w * u) ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-u)) * (w * u) := by
                gcongr
            _ = ((k : ℝ) ^ 40)⁻¹ * w * (u * Real.exp (-u)) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * w * 1 := by gcongr
            _ = ((k : ℝ) ^ 40)⁻¹ * (w + 0) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)) := by
                gcongr
                · linarith
                · positivity
        · calc α * (w * u) ^ 2 ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-u)) * (w * u) ^ 2 := by
                gcongr
            _ = ((k : ℝ) ^ 40)⁻¹ * w ^ 2 * (u ^ 2 * Real.exp (-u)) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * w ^ 2 * 2 := by gcongr
            _ = ((k : ℝ) ^ 40)⁻¹ * (2 * w ^ 2 + 0) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2) := by
                gcongr
                · linarith [sq_nonneg w]
                · positivity
      · push Not at hp2q
        have ht_ge2 : (3 / 8) * (lam * p) ≤ t := by dsimp only [t]; nlinarith
        have hlp_ge : 2 * (lam * Δ₀) ≤ lam * p := by nlinarith
        have hexp : α ≤ ((k : ℝ) ^ 40)⁻¹ * Real.exp (-(27 / 1024) * lam * p) := by
          rw [← exp_neg_mul_log_eq_inv_pow hk 40, ← Real.exp_add]
          refine hd.trans (Real.exp_le_exp.mpr ?_)
          have hnum : 3 * ((3 / 8) * (lam * p)) ^ 2 ≤ 3 * t ^ 2 := by gcongr
          have hdiv : (27 / 512) * (lam * p) ≤ 3 * t ^ 2 / (8 * (lam * p)) := by
            have h1 : (27 / 512) * (lam * p) =
                3 * ((3 / 8) * (lam * p)) ^ 2 / (8 * (lam * p)) := by
              have := (mul_pos hlam hp_pos).ne'
              field_simp; ring
            rw [h1]
            exact div_le_div_of_nonneg_right hnum (by positivity)
          have h40 : 40 * Real.log (k : ℝ) ≤ (27 / 1024) * lam * p := by linarith
          have hneg : -3 * t ^ 2 / (8 * (lam * p)) = -(3 * t ^ 2 / (8 * (lam * p))) := by ring
          linarith
        have ha_pos : 0 < (27 / 1024 : ℝ) * lam := by positivity
        have hm1 : p * Real.exp (-(27 / 1024) * lam * p) ≤ 1024 / (27 * lam) := by
          have h1 := mul_exp_neg_le ha_pos hp0
          have heq1 : -((27 / 1024 : ℝ) * lam) * p = -(27 / 1024) * lam * p := by ring
          have heq2 : 1 / ((27 / 1024 : ℝ) * lam) = 1024 / (27 * lam) := by ring
          rw [heq1, heq2] at h1
          exact h1
        have hm2 : p ^ 2 * Real.exp (-(27 / 1024) * lam * p) ≤ 2 * (1024 / (27 * lam)) ^ 2 := by
          have h2 := sq_mul_exp_neg_le ha_pos hp0
          have heq1 : -((27 / 1024 : ℝ) * lam) * p = -(27 / 1024) * lam * p := by ring
          have heq2 : 2 / ((27 / 1024 : ℝ) * lam) ^ 2 = 2 * (1024 / (27 * lam)) ^ 2 := by ring
          rw [heq1, heq2] at h2
          exact h2
        have hqp_nn : 0 ≤ p - q₀ := by linarith
        have hpq_le : p - q₀ ≤ p := by linarith
        rw [habs]
        constructor
        · calc α * (p - q₀)
              ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-(27 / 1024) * lam * p)) * p :=
                mul_le_mul hexp hpq_le hqp_nn (by positivity)
            _ = ((k : ℝ) ^ 40)⁻¹ * (p * Real.exp (-(27 / 1024) * lam * p)) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (1024 / (27 * lam)) :=
                mul_le_mul_of_nonneg_left hm1 (by positivity)
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · calc α * (p - q₀) ^ 2
              ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-(27 / 1024) * lam * p)) * p ^ 2 :=
                mul_le_mul hexp (pow_le_pow_left₀ hqp_nn hpq_le 2) (sq_nonneg _) (by positivity)
            _ = ((k : ℝ) ^ 40)⁻¹ * (p ^ 2 * Real.exp (-(27 / 1024) * lam * p)) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (2 * (1024 / (27 * lam)) ^ 2) :=
                mul_le_mul_of_nonneg_left hm2 (by positivity)
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith [sq_nonneg w]) (by positivity)

private lemma large_S_mem_mul_diff_lt {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam p q₀ Δ₀ w : ℝ}
    (hlam : 0 < lam) (hp0 : 0 ≤ p) (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam)
    (hqΔ : Δ₀ < q₀) (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam))
    (hlt : 2 * w < -(p - q₀)) :
    let α := ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2}).toReal
    α * |p - q₀| ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)) ∧
    α * |p - q₀| ^ 2 ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2) := by
  intro α
  rcases large_bin_params hk hlam hΔ hqΔ hw with
    ⟨h103, hΔ_pos, hq_pos, hw_pos, hw_lt, hw2, hlamw, hlamΔ⟩
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  focus
      have habs : |p - q₀| = q₀ - p := by
        rw [abs_of_neg (by linarith), neg_sub]
      have hsub : {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2} ⊆
          {Y : ℕ | lam * (q₀ - w / 2) ≤ (Y : ℝ)} := by
        intro Y hY; simp only [Set.mem_ofPred_eq] at hY ⊢
        have := (abs_le.mp hY).1
        rw [le_sub_iff_add_le, le_div_iff₀ hlam] at this
        linarith
      set t := lam * (q₀ - w / 2) - lam * p
      have ht_ge : (3 / 4) * (lam * (q₀ - p)) ≤ t := by dsimp only [t]; nlinarith
      have ht_ge0 : 0 ≤ t := by nlinarith
      have hsub' : {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2} ⊆
          {Y : ℕ | lam * p + t ≤ (Y : ℝ)} := by
        intro Y hY; have := hsub hY; simp only [Set.mem_ofPred_eq] at this ⊢
        dsimp only [t]; linarith
      have hd := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub').trans
        (poisson_upper_tail_dispatch (mul_nonneg hlam.le hp0) ht_ge0)
      by_cases ht2 : t ≤ 2 * (lam * p)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ht2)] at hd
        set u := (q₀ - p) / w
        have hu2 : 2 < u := (lt_div_iff₀ hw_pos).mpr (by linarith)
        have hwu : w * u = q₀ - p := mul_div_cancel₀ _ hw_pos.ne'
        have hexp : α ≤ ((k : ℝ) ^ 40)⁻¹ * Real.exp (-u) := by
          rw [← exp_neg_mul_log_eq_inv_pow hk 40, ← Real.exp_add]
          refine hd.trans (Real.exp_le_exp.mpr ?_)
          have hp_pos : 0 < lam * p := by nlinarith
          have hqp_nn : 0 ≤ q₀ - p := by linarith
          have hnum : 2 * ((3 / 4) * (lam * (q₀ - p))) ^ 2 ≤ 2 * t ^ 2 := by gcongr
          have hden : 9 * (lam * p) ≤ 9 * (lam * q₀) := by nlinarith
          have hdiv : 2 * ((3 / 4) * (lam * (q₀ - p))) ^ 2 / (9 * (lam * q₀)) ≤
              2 * t ^ 2 / (9 * (lam * p)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
          have heq : 2 * ((3 / 4) * (lam * (q₀ - p))) ^ 2 / (9 * (lam * q₀)) =
              450 * u ^ 2 * Real.log (k : ℝ) := by
            have hlam_ne : lam ≠ 0 := hlam.ne'
            have hq_ne : q₀ ≠ 0 := hq_pos.ne'
            calc 2 * ((3 / 4) * (lam * (q₀ - p))) ^ 2 / (9 * (lam * q₀))
                = lam ^ 2 * (w * u) ^ 2 / (8 * lam * q₀) := by rw [hwu]; ring
              _ = lam ^ 2 * (w ^ 2 * u ^ 2) / (8 * lam * q₀) := by ring
              _ = lam ^ 2 * ((3600 * q₀ * Real.log (k : ℝ) / lam) * u ^ 2) /
                    (8 * lam * q₀) := by rw [hw2]
              _ = 450 * u ^ 2 * Real.log (k : ℝ) := by field_simp; ring
          have hu4 : 4 ≤ u ^ 2 := by nlinarith
          have hu_le : u ≤ u ^ 2 := by nlinarith
          have h1 : 40 * Real.log (k : ℝ) ≤ 10 * (u ^ 2 * Real.log (k : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hu4 (show 0 ≤ Real.log (k : ℝ) by linarith)
            linarith
          have h2 : u ≤ u ^ 2 * Real.log (k : ℝ) := by
            calc u ≤ u ^ 2 := hu_le
              _ = u ^ 2 * 1 := (mul_one _).symm
              _ ≤ u ^ 2 * Real.log (k : ℝ) := by gcongr; linarith
          have hneg : -2 * t ^ 2 / (9 * (lam * p)) = -(2 * t ^ 2 / (9 * (lam * p))) := by ring
          linarith
        have hm1 : u * Real.exp (-u) ≤ 1 := by
          simpa using mul_exp_neg_le zero_lt_one (by linarith : 0 ≤ u)
        have hm2 : u ^ 2 * Real.exp (-u) ≤ 2 := by
          simpa using sq_mul_exp_neg_le zero_lt_one (by linarith : 0 ≤ u)
        rw [habs, ← hwu]
        constructor
        · calc α * (w * u) ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-u)) * (w * u) := by
                gcongr
            _ = ((k : ℝ) ^ 40)⁻¹ * w * (u * Real.exp (-u)) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * w * 1 := by gcongr
            _ = ((k : ℝ) ^ 40)⁻¹ * (w + 0) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)) := by
                gcongr
                · linarith
                · positivity
        · calc α * (w * u) ^ 2 ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-u)) * (w * u) ^ 2 := by
                gcongr
            _ = ((k : ℝ) ^ 40)⁻¹ * w ^ 2 * (u ^ 2 * Real.exp (-u)) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * w ^ 2 * 2 := by gcongr
            _ = ((k : ℝ) ^ 40)⁻¹ * (2 * w ^ 2 + 0) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2) := by
                gcongr
                · linarith [sq_nonneg w]
                · positivity
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ht2)] at hd
        have hexp : α ≤ ((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 32) * lam * (q₀ - p)) := by
          rw [← exp_neg_mul_log_eq_inv_pow hk 40, ← Real.exp_add]
          refine hd.trans (Real.exp_le_exp.mpr ?_)
          have h1 : (3 / 16 : ℝ) * (lam * (q₀ - p)) ≤ t / 4 := by linarith
          have h2 : (3 / 32 : ℝ) * (lam * (q₀ - p)) ≥ (3 / 16 : ℝ) * (lam * w) := by nlinarith
          have h3 : (40 : ℝ) * Real.log (k : ℝ) ≤ (3 / 32 : ℝ) * (lam * (q₀ - p)) := by linarith
          linarith
        have ha_pos : 0 < (3 / 32 : ℝ) * lam := by positivity
        have hqp0 : 0 ≤ q₀ - p := by linarith
        have hm1 : (q₀ - p) * Real.exp (-(3 / 32) * lam * (q₀ - p)) ≤ 32 / (3 * lam) := by
          have h1 := mul_exp_neg_le ha_pos hqp0
          have heq1 : -((3 / 32 : ℝ) * lam) * (q₀ - p) = -(3 / 32) * lam * (q₀ - p) := by ring
          have heq2 : 1 / ((3 / 32 : ℝ) * lam) = 32 / (3 * lam) := by ring
          rw [heq1, heq2] at h1
          exact h1
        have hm2 : (q₀ - p) ^ 2 * Real.exp (-(3 / 32) * lam * (q₀ - p)) ≤
            2 * (32 / (3 * lam)) ^ 2 := by
          have h2 := sq_mul_exp_neg_le ha_pos hqp0
          have heq1 : -((3 / 32 : ℝ) * lam) * (q₀ - p) = -(3 / 32) * lam * (q₀ - p) := by ring
          have heq2 : 2 / ((3 / 32 : ℝ) * lam) ^ 2 = 2 * (32 / (3 * lam)) ^ 2 := by ring
          rw [heq1, heq2] at h2
          exact h2
        have hrat : 32 / (3 * lam) ≤ 1024 / (27 * lam) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        rw [habs]
        constructor
        · calc α * (q₀ - p)
              ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 32) * lam * (q₀ - p))) * (q₀ - p) :=
                mul_le_mul hexp le_rfl hqp0 (by positivity)
            _ = ((k : ℝ) ^ 40)⁻¹ * ((q₀ - p) * Real.exp (-(3 / 32) * lam * (q₀ - p))) := by ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (32 / (3 * lam)) :=
                mul_le_mul_of_nonneg_left hm1 (by positivity)
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · calc α * (q₀ - p) ^ 2
              ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 32) * lam * (q₀ - p))) * (q₀ - p) ^ 2 :=
                mul_le_mul hexp le_rfl (sq_nonneg _) (by positivity)
            _ = ((k : ℝ) ^ 40)⁻¹ * ((q₀ - p) ^ 2 * Real.exp (-(3 / 32) * lam * (q₀ - p))) := by
                ring
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (2 * (32 / (3 * lam)) ^ 2) :=
                mul_le_mul_of_nonneg_left hm2 (by positivity)
            _ ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2) := by
                have hsq_rat : (32 / (3 * lam)) ^ 2 ≤ (1024 / (27 * lam)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hrat 2
                exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg w]) (by positivity)

theorem large_S_mem_mul_diff_le {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam p q₀ Δ₀ w : ℝ}
    (hlam : 0 < lam) (hp0 : 0 ≤ p) (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam)
    (hqΔ : Δ₀ < q₀) (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam))
    (hpq : w < |p - q₀|) :
    let α := ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
      {Y : ℕ | |(Y : ℝ) / lam - q₀| ≤ w / 2}).toReal
    α * |p - q₀| ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)) ∧
    α * |p - q₀| ^ 2 ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2) := by
  intro α
  have hw_pos : 0 < w := by
    rw [hw]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by
      have h103 := log_ge_103_of_ge_pow150 hk
      have hΔ_pos : 0 < Δ₀ := by rw [hΔ]; positivity
      have hq_pos : 0 < q₀ := hΔ_pos.trans hqΔ
      positivity))
  by_cases hpq2 : |p - q₀| ≤ 2 * w
  · have hprob := large_S_mem_prob_le hk hlam hp0 hΔ hqΔ hw hpq
    have hprob' : α ≤ 2 * ((k : ℝ) ^ 40)⁻¹ := hprob
    constructor
    · calc α * |p - q₀| ≤ (2 * ((k : ℝ) ^ 40)⁻¹) * (2 * w) := by gcongr
        _ = ((k : ℝ) ^ 40)⁻¹ * (4 * w) := by ring
        _ ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1024 / (27 * lam) by positivity]
    · have hsq : |p - q₀| ^ 2 ≤ (2 * w) ^ 2 := by gcongr
      calc α * |p - q₀| ^ 2 ≤ (2 * ((k : ℝ) ^ 40)⁻¹) * (2 * w) ^ 2 := by gcongr
        _ = ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2) := by ring
        _ ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 2 * (1024 / (27 * lam)) ^ 2 by positivity]
  · push Not at hpq2
    rcases lt_abs.mp hpq2 with hgt | hlt
    · exact large_S_mem_mul_diff_gt hk hlam hp0 hΔ hqΔ hw hgt
    · exact large_S_mem_mul_diff_lt hk hlam hp0 hΔ hqΔ hw hlt

theorem large_emp_flip_prob_le {k : ℕ} (hk : 2 ^ 150 ≤ k) {lam p q₀ Δ₀ w : ℝ}
    (hlam : 0 < lam) (hp0 : 0 ≤ p) (hΔ : Δ₀ = 14400 * Real.log (k : ℝ) / lam)
    (hqΔ : Δ₀ < q₀) (hw : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam))
    (hpq : w / 4 < |p - q₀|) :
    (if q₀ ≤ p then
        ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
          {Z : ℕ | (Z : ℝ) ≤ lam * q₀}).toReal
      else
        ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
          {Z : ℕ | lam * q₀ ≤ (Z : ℝ)}).toReal) ≤ ((k : ℝ) ^ 40)⁻¹ := by
  rcases large_bin_params hk hlam hΔ hqΔ hw with
    ⟨h103, hΔ_pos, hq_pos, hw_pos, _, hw2, hlamw, hlamΔ⟩
  rw [← exp_neg_mul_log_eq_inv_pow hk 40]
  by_cases hqp : q₀ ≤ p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hqp)]
    have hp_pos : 0 < p := lt_of_lt_of_le hq_pos hqp
    set t := lam * p - lam * q₀
    have ht_ge : lam * w / 4 ≤ t := by
      have h1 : w / 4 < p - q₀ := by rwa [abs_of_nonneg (by linarith)] at hpq
      dsimp only [t]; nlinarith
    have hsub : {Z : ℕ | (Z : ℝ) ≤ lam * q₀} ⊆ {Z : ℕ | (Z : ℝ) ≤ lam * p - t} := by
      intro Z hZ; simp only [Set.mem_ofPred_eq] at hZ ⊢; dsimp only [t]; linarith
    have hd := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub).trans
      (poissonPMF_lower_tail_le (mul_pos hlam hp_pos) (by linarith))
    refine hd.trans (Real.exp_le_exp.mpr ?_)
    by_cases hp2q : p ≤ 2 * q₀
    · have hnum : 3 * (lam * w / 4) ^ 2 ≤ 3 * t ^ 2 := by gcongr
      have hden : 8 * (lam * p) ≤ 16 * (lam * q₀) := by nlinarith
      have hdiv : 3 * (lam * w / 4) ^ 2 / (16 * (lam * q₀)) ≤ 3 * t ^ 2 / (8 * (lam * p)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have heq : 3 * (lam * w / 4) ^ 2 / (16 * (lam * q₀)) = (675 / 16) * Real.log (k : ℝ) := by
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have hq_ne : q₀ ≠ 0 := hq_pos.ne'
        calc 3 * (lam * w / 4) ^ 2 / (16 * (lam * q₀))
            = 3 * lam ^ 2 * w ^ 2 / (256 * lam * q₀) := by ring
          _ = 3 * lam ^ 2 * (3600 * q₀ * Real.log (k : ℝ) / lam) / (256 * lam * q₀) := by rw [hw2]
          _ = (675 / 16) * Real.log (k : ℝ) := by field_simp; ring
      have hneg : -3 * t ^ 2 / (8 * (lam * p)) = -(3 * t ^ 2 / (8 * (lam * p))) := by ring
      linarith
    · push Not at hp2q
      have ht_ge2 : lam * p / 2 ≤ t := by dsimp only [t]; nlinarith
      have hnum : 3 * (lam * p / 2) ^ 2 ≤ 3 * t ^ 2 := by gcongr
      have hdiv : (3 / 32) * (lam * p) ≤ 3 * t ^ 2 / (8 * (lam * p)) := by
        have h1 : (3 / 32) * (lam * p) = 3 * (lam * p / 2) ^ 2 / (8 * (lam * p)) := by
          have := (mul_pos hlam hp_pos).ne'
          field_simp; ring
        rw [h1]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have hlp_ge : 2 * (lam * Δ₀) ≤ lam * p := by nlinarith
      have hneg : -3 * t ^ 2 / (8 * (lam * p)) = -(3 * t ^ 2 / (8 * (lam * p))) := by ring
      linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hqp)]
    push Not at hqp
    set t := lam * q₀ - lam * p
    have ht_ge : lam * w / 4 ≤ t := by
      have h1 : w / 4 < q₀ - p := by
        have := hpq
        rwa [abs_of_neg (by linarith), neg_sub] at this
      dsimp only [t]; nlinarith
    have hsub : {Z : ℕ | lam * q₀ ≤ (Z : ℝ)} ⊆ {Z : ℕ | lam * p + t ≤ (Z : ℝ)} := by
      intro Z hZ; simp only [Set.mem_ofPred_eq] at hZ ⊢; dsimp only [t]; linarith
    have hd := (poisson_subset_toReal_le (mul_nonneg hlam.le hp0) hsub).trans
      (poisson_upper_tail_dispatch (mul_nonneg hlam.le hp0) (by linarith))
    refine hd.trans ?_
    split_ifs with ht2
    · refine Real.exp_le_exp.mpr ?_
      have hp_pos : 0 < lam * p := by nlinarith
      have hnum : 2 * (lam * w / 4) ^ 2 ≤ 2 * t ^ 2 := by gcongr
      have hden : 9 * (lam * p) ≤ 9 * (lam * q₀) := by nlinarith
      have hdiv : 2 * (lam * w / 4) ^ 2 / (9 * (lam * q₀)) ≤ 2 * t ^ 2 / (9 * (lam * p)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have heq : 2 * (lam * w / 4) ^ 2 / (9 * (lam * q₀)) = 50 * Real.log (k : ℝ) := by
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have hq_ne : q₀ ≠ 0 := hq_pos.ne'
        calc 2 * (lam * w / 4) ^ 2 / (9 * (lam * q₀))
            = lam ^ 2 * w ^ 2 / (72 * lam * q₀) := by ring
          _ = lam ^ 2 * (3600 * q₀ * Real.log (k : ℝ) / lam) / (72 * lam * q₀) := by rw [hw2]
          _ = 50 * Real.log (k : ℝ) := by field_simp; ring
      have hneg : -2 * t ^ 2 / (9 * (lam * p)) = -(2 * t ^ 2 / (9 * (lam * p))) := by ring
      linarith
    · refine Real.exp_le_exp.mpr ?_
      linarith

end PoissonChernoffWrappers

end

end Papers.arxiv_2508_03826
