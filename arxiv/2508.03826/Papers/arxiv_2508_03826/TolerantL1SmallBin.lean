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

public import Papers.arxiv_2508_03826.TolerantL1Tails
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Small-Bin Bias and Variance Bounds for the Sublinear Tolerant `ℓ₁` Estimator

Conditional bias and variance helpers (`abs_clamp_sub_self_le`, `clamp_bias_le_of_mean`,
`bin_cond_split`) and the small-bin (`q₀ ≤ Δ₀`) moment theorem `smallBinEst_moments`.
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal Polynomial

public section

section BinMomentHelpers

theorem abs_clamp_sub_self_le {M T x : ℝ} (hM : 0 < M) (hT : |T| ≤ M / 2) :
    |clamp M x - x| ≤ 2 * (x - T) ^ 2 / M := by
  have hT_le : T ≤ M / 2 := (abs_le.mp hT).2
  have hT_ge : -M / 2 ≤ T := by linarith [(abs_le.mp hT).1]
  by_cases h1 : x < -M
  · have hcl : clamp M x = -M := by
      rw [clamp_def, min_eq_right (by linarith), max_eq_left (by linarith)]
    have hdiff : |x - T| = T - x := by rw [abs_of_neg (by linarith), neg_sub]
    have hcl_abs : |clamp M x - x| = -M - x := by rw [hcl, abs_of_nonneg (by linarith)]
    have hM2 : M / 2 ≤ |x - T| := by linarith
    have hle1 : |clamp M x - x| ≤ |x - T| := by linarith
    have hle2 : 1 ≤ 2 * |x - T| / M := (one_le_div hM).mpr (by linarith)
    calc |clamp M x - x| ≤ |x - T| := hle1
      _ = |x - T| * 1 := (mul_one _).symm
      _ ≤ |x - T| * (2 * |x - T| / M) := mul_le_mul_of_nonneg_left hle2 (abs_nonneg _)
      _ = 2 * (x - T) ^ 2 / M := by rw [← sq_abs (x - T)]; ring
  · push Not at h1
    by_cases h2 : x ≤ M
    · have hcl : clamp M x = x := by
        rw [clamp_def, min_eq_right h2, max_eq_right h1]
      rw [hcl, sub_self, abs_zero]
      positivity
    · push Not at h2
      have hcl : clamp M x = M := by
        rw [clamp_def, min_eq_left h2.le, max_eq_right (by linarith)]
      have hdiff : |x - T| = x - T := abs_of_pos (by linarith)
      have hcl_abs : |clamp M x - x| = x - M := by
        rw [hcl, abs_of_neg (by linarith), neg_sub]
      have hM2 : M / 2 ≤ |x - T| := by linarith
      have hle1 : |clamp M x - x| ≤ |x - T| := by linarith
      have hle2 : 1 ≤ 2 * |x - T| / M := (one_le_div hM).mpr (by linarith)
      calc |clamp M x - x| ≤ |x - T| := hle1
        _ = |x - T| * 1 := (mul_one _).symm
        _ ≤ |x - T| * (2 * |x - T| / M) := mul_le_mul_of_nonneg_left hle2 (abs_nonneg _)
        _ = 2 * (x - T) ^ 2 / M := by rw [← sq_abs (x - T)]; ring

theorem clamp_bias_le_of_mean {P : ℕ → ℝ} (hP : ∀ z, 0 ≤ P z) {X : ℕ → ℝ} {T M : ℝ}
    (hM : 0 < M) (hT : |T| ≤ M / 2)
    (hXs : Summable (fun z : ℕ ↦ X z * P z))
    (hXsum : ∑' z : ℕ, X z * P z = T)
    (hcs : Summable (fun z : ℕ ↦ clamp M (X z) * P z))
    (hvar_s : Summable (fun z : ℕ ↦ (X z - T) ^ 2 * P z)) :
    |∑' z : ℕ, clamp M (X z) * P z - T| ≤ 2 * (∑' z : ℕ, (X z - T) ^ 2 * P z) / M := by
  have heq : (fun z : ℕ ↦ clamp M (X z) * P z - X z * P z) =
      fun z : ℕ ↦ (clamp M (X z) - X z) * P z := by ext z; ring
  have habs_s : Summable (fun z : ℕ ↦ |clamp M (X z) - X z| * P z) := by
    refine Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (abs_nonneg _) (hP z)) (fun z ↦ ?_)
      (hvar_s.mul_left (2 / M))
    have h1 := mul_le_mul_of_nonneg_right (abs_clamp_sub_self_le hM hT (x := X z)) (hP z)
    linarith [show 2 * (X z - T) ^ 2 / M * P z = 2 / M * ((X z - T) ^ 2 * P z) by ring]
  have hnorm := norm_tsum_le_tsum_norm (habs_s.congr fun z ↦ by
    rw [← abs_of_nonneg (hP z), ← abs_mul, ← Real.norm_eq_abs])
  calc |∑' z : ℕ, clamp M (X z) * P z - T|
      = |∑' z : ℕ, (clamp M (X z) - X z) * P z| := by
        rw [← hXsum, ← hcs.tsum_sub hXs, heq]
    _ ≤ ∑' z : ℕ, |clamp M (X z) - X z| * P z := by
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP _)] using hnorm
    _ ≤ ∑' z : ℕ, 2 / M * ((X z - T) ^ 2 * P z) := by
        refine habs_s.tsum_le_tsum (fun z ↦ ?_) (hvar_s.mul_left (2 / M))
        have h1 := mul_le_mul_of_nonneg_right (abs_clamp_sub_self_le hM hT (x := X z)) (hP z)
        linarith [show 2 * (X z - T) ^ 2 / M * P z = 2 / M * ((X z - T) ^ 2 * P z) by ring]
    _ = 2 * (∑' z : ℕ, (X z - T) ^ 2 * P z) / M := by rw [tsum_mul_left]; ring

private lemma log_pow_seven_le {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    (Real.log (k : ℝ)) ^ 7 ≤ 5040 * 10 ^ 7 * Real.exp (0.1 * Real.log (k : ℝ)) := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have h7 := Real.pow_div_factorial_le_exp (0.1 * Real.log (k : ℝ)) (by positivity) 7
  have hfac : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hfac, div_le_iff₀ (by norm_num)] at h7
  have hpow : (0.1 * Real.log (k : ℝ)) ^ 7 = (Real.log (k : ℝ)) ^ 7 / 10 ^ 7 := by ring
  rw [hpow, div_le_iff₀ (by norm_num)] at h7
  linarith

theorem small_growth_deg7_le {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 3 *
        (Real.log (k : ℝ)) ^ 4 * (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) ≤
      (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
  have hm_le := (m_bounds_of_ge_pow150 hk).2.2
  have hm1 : (Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1 ≤ Real.log (k : ℝ) := by linarith
  have hcube : ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 3 * (Real.log (k : ℝ)) ^ 4 ≤
      (Real.log (k : ℝ)) ^ 7 := by
    have h3 := pow_le_pow_left₀ (by positivity) hm1 3
    nlinarith [pow_nonneg (show 0 ≤ Real.log (k : ℝ) by linarith) 4]
  have h7 := log_pow_seven_le hk
  have h576 := pow_576_m_le hk
  have hexp83 : (5040 : ℝ) * 10 ^ 27 ≤ Real.exp (0.83 * Real.log (k : ℝ)) := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have h80 : (80 : ℝ) ≤ 0.83 * Real.log (k : ℝ) := by linarith
    have hpow80 : (2.7 : ℝ) ^ 80 ≤ (Real.exp 1) ^ 80 := pow_le_pow_left₀ (by norm_num) h1.le 80
    have hexp80 : (Real.exp 1) ^ 80 = Real.exp 80 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (5040 : ℝ) * 10 ^ 27 ≤ (2.7 : ℝ) ^ 80 := by norm_num
    exact hnum.trans (hpow80.trans (hexp80 ▸ Real.exp_le_exp.mpr h80))
  have hk_split : (k : ℝ) =
      Real.exp (0.17 * Real.log (k : ℝ)) * Real.exp (0.83 * Real.log (k : ℝ)) := by
    rw [← Real.exp_add, show 0.17 * Real.log (k : ℝ) + 0.83 * Real.log (k : ℝ) = Real.log (k : ℝ)
      by ring, Real.exp_log hk_pos]
  calc ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 3 *
          (Real.log (k : ℝ)) ^ 4 * (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100)
      ≤ (Real.log (k : ℝ)) ^ 7 * (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) := by
          gcongr
    _ ≤ (5040 * 10 ^ 7 * Real.exp (0.1 * Real.log (k : ℝ))) *
          Real.exp (0.07 * Real.log (k : ℝ)) := by
          gcongr
    _ = 5040 * 10 ^ 7 * Real.exp (0.17 * Real.log (k : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = (10 : ℝ) ^ (-20 : ℤ) * (Real.exp (0.17 * Real.log (k : ℝ)) * (5040 * 10 ^ 27)) := by
          norm_num; ring
    _ ≤ (10 : ℝ) ^ (-20 : ℤ) *
          (Real.exp (0.17 * Real.log (k : ℝ)) * Real.exp (0.83 * Real.log (k : ℝ))) := by
          gcongr
    _ = (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) := by rw [← hk_split]

theorem large_growth_deg5_le {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 3 *
        (Real.log (k : ℝ)) ^ 2 * (36 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) ≤
      (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have h576 : (36 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) ≤
      (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) := by gcongr; norm_num
  have hlog : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 4 := by
    have : 1 ≤ Real.log (k : ℝ) := by linarith
    calc (Real.log (k : ℝ)) ^ 2 = (Real.log (k : ℝ)) ^ 2 * 1 ^ 2 := by ring
      _ ≤ (Real.log (k : ℝ)) ^ 2 * (Real.log (k : ℝ)) ^ 2 := by gcongr
      _ = (Real.log (k : ℝ)) ^ 4 := by ring
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity))
    (by positivity)).trans
    ((mul_le_mul_of_nonneg_left h576 (by positivity)).trans (small_growth_deg7_le hk))

theorem log_pow_four_le_k {k : ℕ} (hk : 2 ^ 150 ≤ k) :
    (Real.log (k : ℝ)) ^ 4 ≤ (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) := by
  have h103 := log_ge_103_of_ge_pow150 hk
  have hsg := small_growth_le hk
  have hm1 : (1 : ℝ) ≤ ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 2 := by
    have : 1 ≤ Nat.floor (Real.log (k : ℝ) / 100) := (m_bounds_of_ge_pow150 hk).1
    have : (1 : ℝ) ≤ (Nat.floor (Real.log (k : ℝ) / 100) : ℝ) := by exact_mod_cast this
    nlinarith
  have h576 : (1 : ℝ) ≤ (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) := one_le_pow₀ (by norm_num)
  calc (Real.log (k : ℝ)) ^ 4
      = 1 * (Real.log (k : ℝ)) ^ 4 * 1 := by ring
    _ ≤ ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 2 * (Real.log (k : ℝ)) ^ 4 *
          (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) := by gcongr
    _ ≤ (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) := hsg

theorem bin_cond_split {lam : ℝ} (h0 : 0 ≤ lam) (S : Set ℕ) [DecidablePred (· ∈ S)]
    (A B : ℕ → ℝ) (hA : Summable (fun Z : ℕ ↦ |A Z| * (poissonPMF lam h0 Z).toReal))
    (hB : Summable (fun Z : ℕ ↦ |B Z| * (poissonPMF lam h0 Z).toReal))
    (hA2 : Summable (fun Z : ℕ ↦ (A Z) ^ 2 * (poissonPMF lam h0 Z).toReal))
    (hB2 : Summable (fun Z : ℕ ↦ (B Z) ^ 2 * (poissonPMF lam h0 Z).toReal)) :
    let P := poissonPMF lam h0
    let α := (P.toOuterMeasure S).toReal
    let μA := ∑' Z : ℕ, A Z * (P Z).toReal
    let μB := ∑' Z : ℕ, B Z * (P Z).toReal
    let f : ℕ → ℕ → ℝ := fun y z ↦ if y ∈ S then A z else B z
    (∑' y : ℕ, ∑' z : ℕ, f y z * (P y).toReal * (P z).toReal) = α * μA + (1 - α) * μB ∧
    (∑' y : ℕ, ∑' z : ℕ, (f y z - (α * μA + (1 - α) * μB)) ^ 2 * (P y).toReal * (P z).toReal) =
      α * (∑' Z : ℕ, (A Z - μA) ^ 2 * (P Z).toReal) +
        (1 - α) * (∑' Z : ℕ, (B Z - μB) ^ 2 * (P Z).toReal) +
        α * (1 - α) * (μA - μB) ^ 2 := by
  intro P α μA μB f
  have hP0 := poisson_summable_one h0
  have hP1 := poisson_tsum_one h0
  have hAs : Summable (fun Z : ℕ ↦ A Z * (P Z).toReal) :=
    Summable.of_norm_bounded hA fun Z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hBs : Summable (fun Z : ℕ ↦ B Z * (P Z).toReal) :=
    Summable.of_norm_bounded hB fun Z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hα : α = ∑' y : ℕ, (if y ∈ S then (1 : ℝ) else 0) * (P y).toReal :=
    poisson_event_prob h0 S
  have h1α : 1 - α = ∑' y : ℕ, (if y ∈ S then (0 : ℝ) else 1) * (P y).toReal := by
    have heq : (fun y : ℕ ↦ (if y ∈ S then (0 : ℝ) else 1) * (P y).toReal) =
        fun y : ℕ ↦ (P y).toReal - (if y ∈ S then (1 : ℝ) else 0) * (P y).toReal := by
      ext y; by_cases hy : y ∈ S <;> simp [hy]
    have hs1 : Summable (fun y : ℕ ↦ (if y ∈ S then (1 : ℝ) else 0) * (P y).toReal) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun y ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hP0
    rw [heq, hP0.tsum_sub hs1, hP1, hα]
  have hmean : (∑' y : ℕ, ∑' z : ℕ, f y z * (P y).toReal * (P z).toReal) =
      α * μA + (1 - α) * μB := by
    have hinner : ∀ y : ℕ, (∑' z : ℕ, f y z * (P y).toReal * (P z).toReal) =
        (if y ∈ S then μA * (P y).toReal else μB * (P y).toReal) := by
      intro y
      by_cases hy : y ∈ S
      · simp only [f, hy, ↓reduceIte]
        have heq : (fun z : ℕ ↦ A z * (P y).toReal * (P z).toReal) =
            fun z : ℕ ↦ (P y).toReal * (A z * (P z).toReal) := by ext z; ring
        rw [heq, tsum_mul_left]; dsimp only [μA]; ring
      · simp only [f, hy, ↓reduceIte]
        have heq : (fun z : ℕ ↦ B z * (P y).toReal * (P z).toReal) =
            fun z : ℕ ↦ (P y).toReal * (B z * (P z).toReal) := by ext z; ring
        rw [heq, tsum_mul_left]; dsimp only [μB]; ring
    simp_rw [hinner]
    have heq : (fun y : ℕ ↦ if y ∈ S then μA * (P y).toReal else μB * (P y).toReal) =
        fun y : ℕ ↦ μA * ((if y ∈ S then (1 : ℝ) else 0) * (P y).toReal) +
          μB * ((if y ∈ S then (0 : ℝ) else 1) * (P y).toReal) := by
      ext y; by_cases hy : y ∈ S <;> simp [hy]
    have hs1 : Summable (fun y : ℕ ↦ (if y ∈ S then (1 : ℝ) else 0) * (P y).toReal) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun y ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hP0
    have hs2 : Summable (fun y : ℕ ↦ (if y ∈ S then (0 : ℝ) else 1) * (P y).toReal) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun y ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hP0
    rw [heq, (hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left,
      ← hα, ← h1α]
    ring
  refine ⟨hmean, ?_⟩
  set μ := α * μA + (1 - α) * μB
  have hA_var_id : (∑' Z : ℕ, (A Z - μ) ^ 2 * (P Z).toReal) =
      (∑' Z : ℕ, (A Z - μA) ^ 2 * (P Z).toReal) + (μA - μ) ^ 2 := by
    have heq : (fun Z : ℕ ↦ (A Z - μ) ^ 2 * (P Z).toReal) =
        fun Z : ℕ ↦ (A Z - μA) ^ 2 * (P Z).toReal +
          2 * (μA - μ) * (A Z * (P Z).toReal) +
          ((μ - μA) ^ 2 - 2 * μA * (μA - μ)) * (P Z).toReal := by
      ext Z; ring
    have hA_sub_s : Summable (fun Z : ℕ ↦ (A Z - μA) ^ 2 * (P Z).toReal) := by
      have heq' : (fun Z : ℕ ↦ (A Z - μA) ^ 2 * (P Z).toReal) =
          fun Z : ℕ ↦ (A Z) ^ 2 * (P Z).toReal - 2 * μA * (A Z * (P Z).toReal) +
            μA ^ 2 * (P Z).toReal := by ext Z; ring
      rw [heq']; exact ((hA2.sub (hAs.mul_left _)).add (hP0.mul_left _))
    rw [heq, ((hA_sub_s.add (hAs.mul_left _)).tsum_add (hP0.mul_left _)),
      hA_sub_s.tsum_add (hAs.mul_left _), tsum_mul_left, tsum_mul_left, hP1]
    change (∑' Z : ℕ, (A Z - μA) ^ 2 * (P Z).toReal) + 2 * (μA - μ) * μA +
      ((μ - μA) ^ 2 - 2 * μA * (μA - μ)) * 1 = _
    ring
  have hB_var_id : (∑' Z : ℕ, (B Z - μ) ^ 2 * (P Z).toReal) =
      (∑' Z : ℕ, (B Z - μB) ^ 2 * (P Z).toReal) + (μB - μ) ^ 2 := by
    have heq : (fun Z : ℕ ↦ (B Z - μ) ^ 2 * (P Z).toReal) =
        fun Z : ℕ ↦ (B Z - μB) ^ 2 * (P Z).toReal +
          2 * (μB - μ) * (B Z * (P Z).toReal) +
          ((μ - μB) ^ 2 - 2 * μB * (μB - μ)) * (P Z).toReal := by
      ext Z; ring
    have hB_sub_s : Summable (fun Z : ℕ ↦ (B Z - μB) ^ 2 * (P Z).toReal) := by
      have heq' : (fun Z : ℕ ↦ (B Z - μB) ^ 2 * (P Z).toReal) =
          fun Z : ℕ ↦ (B Z) ^ 2 * (P Z).toReal - 2 * μB * (B Z * (P Z).toReal) +
            μB ^ 2 * (P Z).toReal := by ext Z; ring
      rw [heq']; exact ((hB2.sub (hBs.mul_left _)).add (hP0.mul_left _))
    rw [heq, ((hB_sub_s.add (hBs.mul_left _)).tsum_add (hP0.mul_left _)),
      hB_sub_s.tsum_add (hBs.mul_left _), tsum_mul_left, tsum_mul_left, hP1]
    change (∑' Z : ℕ, (B Z - μB) ^ 2 * (P Z).toReal) + 2 * (μB - μ) * μB +
      ((μ - μB) ^ 2 - 2 * μB * (μB - μ)) * 1 = _
    ring
  have hinner : ∀ y : ℕ, (∑' z : ℕ, (f y z - μ) ^ 2 * (P y).toReal * (P z).toReal) =
      if y ∈ S then (∑' z : ℕ, (A z - μ) ^ 2 * (P z).toReal) * (P y).toReal
      else (∑' z : ℕ, (B z - μ) ^ 2 * (P z).toReal) * (P y).toReal := by
    intro y
    by_cases hy : y ∈ S
    · simp only [f, hy, ↓reduceIte]
      have heq : (fun z : ℕ ↦ (A z - μ) ^ 2 * (P y).toReal * (P z).toReal) =
          fun z : ℕ ↦ (P y).toReal * ((A z - μ) ^ 2 * (P z).toReal) := by ext z; ring
      rw [heq, tsum_mul_left, mul_comm]
    · simp only [f, hy, ↓reduceIte]
      have heq : (fun z : ℕ ↦ (B z - μ) ^ 2 * (P y).toReal * (P z).toReal) =
          fun z : ℕ ↦ (P y).toReal * ((B z - μ) ^ 2 * (P z).toReal) := by ext z; ring
      rw [heq, tsum_mul_left, mul_comm]
  simp_rw [hinner]
  set VA := ∑' Z : ℕ, (A Z - μ) ^ 2 * (P Z).toReal
  set VB := ∑' Z : ℕ, (B Z - μ) ^ 2 * (P Z).toReal
  have heq : (fun y : ℕ ↦ if y ∈ S then VA * (P y).toReal else VB * (P y).toReal) =
      fun y : ℕ ↦ VA * ((if y ∈ S then (1 : ℝ) else 0) * (P y).toReal) +
        VB * ((if y ∈ S then (0 : ℝ) else 1) * (P y).toReal) := by
    ext y; by_cases hy : y ∈ S <;> simp [hy]
  have hs1 : Summable (fun y : ℕ ↦ (if y ∈ S then (1 : ℝ) else 0) * (P y).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun y ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hP0
  have hs2 : Summable (fun y : ℕ ↦ (if y ∈ S then (0 : ℝ) else 1) * (P y).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun y ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hP0
  rw [heq, (hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left,
    ← hα, ← h1α]
  change VA * α + VB * (1 - α) = _
  rw [hA_var_id, hB_var_id]
  dsimp only [μ]
  ring

theorem factorial_le_pow_self (r m : ℕ) (hr : r ≤ m) :
    (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by
  have h1 : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
  have h2 : r ^ r ≤ m ^ r := Nat.pow_le_pow_left hr r
  exact_mod_cast h1.trans h2

theorem prob_le_one {P : PMF ℕ} {S : Set ℕ} : (P.toOuterMeasure S).toReal ≤ 1 := by
  have hle : P.toOuterMeasure S ≤ 1 := by
    rw [PMF.toOuterMeasure_apply, ← P.tsum_coe]
    exact tsum_le_tsum (fun n ↦ Set.indicator_le_self _ _ _)
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
    ENNReal.one_ne_top).mpr hle

theorem poisson_one_sub_event_prob {lam : ℝ} (h0 : 0 ≤ lam) (S T : Set ℕ)
    (hT : ∀ y : ℕ, y ∈ T ↔ y ∉ S) :
    1 - ((poissonPMF lam h0).toOuterMeasure S).toReal =
      ((poissonPMF lam h0).toOuterMeasure T).toReal := by
  classical
  have hP0 := poisson_summable_one h0
  have hP1 := poisson_tsum_one h0
  rw [poisson_event_prob h0 S, poisson_event_prob h0 T]
  have heq : (fun y : ℕ ↦ (if y ∈ T then (1 : ℝ) else 0) * (poissonPMF lam h0 y).toReal) =
      fun y : ℕ ↦ (poissonPMF lam h0 y).toReal -
        (if y ∈ S then (1 : ℝ) else 0) * (poissonPMF lam h0 y).toReal := by
    ext y; by_cases hy : y ∈ S <;> simp [hy, hT y]
  have hs1 : Summable (fun y : ℕ ↦
      (if y ∈ S then (1 : ℝ) else 0) * (poissonPMF lam h0 y).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun y ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hP0
  rw [heq, hP0.tsum_sub hs1, hP1]

end BinMomentHelpers

section SmallBinMomentTheorem

private lemma smallBin_varX_le {k m : ℕ} (hk : 2 ^ 150 ≤ k) {η lam Δ₀ p q₀ : ℝ}
    (hη : 0 < η)
    (hlam_eq : lam = (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ)))
    (hm_eq : m = Nat.floor (Real.log (k : ℝ) / 100))
    (hΔ_eq : Δ₀ = (14400 : ℝ) * Real.log (k : ℝ) / lam)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q₀) (hqΔ : q₀ ≤ Δ₀) (hp4 : p ≤ 4 * Δ₀) :
    let P := poissonPMF (lam * p) (mul_nonneg (by
      have h103 := log_ge_103_of_ge_pow150 hk
      have _ : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
      rw [hlam_eq]; positivity) hp0)
    let Ps := smallBinPoly m Δ₀ q₀
    let X : ℕ → ℝ := fun z ↦ ∑ j ∈ Finset.range (m + 1), Ps.coeff j * shiftedDescEst lam 0 j z
    (∑' z : ℕ, (X z - Ps.eval p) ^ 2 * (P z).toReal) ≤ 10 ^ (-22 : ℤ) * η ^ 4 * (k : ℝ)⁻¹ ∧
    (∑' z : ℕ, (X z - Ps.eval p) ^ 2 * (P z).toReal) ≤
        10 ^ (-14 : ℤ) * ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 3 *
        (Real.log (k : ℝ)) ^ 4 * (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) *
        (k : ℝ)⁻¹ * (((k : ℝ) * Δ₀) * η ^ 2 / (k : ℝ)) := by
  classical
  have h103 := log_ge_103_of_ge_pow150 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ_eq]; positivity
  have hm_bds := m_bounds_of_ge_pow150 hk
  have hm1 : 1 ≤ m := hm_eq ▸ hm_bds.1
  have hm_le : (m : ℝ) ≤ Real.log (k : ℝ) / 100 := hm_eq ▸ hm_bds.2.2
  have hlamΔ : lam * Δ₀ = 14400 * Real.log (k : ℝ) := by rw [hΔ_eq, mul_div_cancel₀ _ hlam.ne']
  have hΔ_expr : Δ₀ = 14400 * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / ((10 ^ 16 : ℝ) * (k : ℝ)) := by
    rw [hΔ_eq, hlam_eq]
    have hne_k := hk_pos.ne'
    have hne_η := hη.ne'
    have hne_log : Real.log (k : ℝ) ≠ 0 := by linarith
    field_simp
  intro P Ps X
  have hPs := smallBinPoly_spec hΔ_pos hq0 hqΔ hm1
  have hv := var_polyDescEst_le (fun j ↦ Ps.coeff j) m hlam hp0 (q₀ := 0)
  have heval_eq : ∑ j ∈ Finset.range (m + 1), Ps.coeff j * (p - 0) ^ j = Ps.eval p := by
    simp only [sub_zero]
    exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPs.1) p).symm
  rw [heval_eq] at hv
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (Ps.coeff j) ^ 2 * ∑ r ∈ Finset.Icc 1 j,
        (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          (p - 0) ^ (2 * (j - r)) ≤
      1600 * Δ₀ ^ 2 * (m : ℝ) * (576 : ℝ) ^ m / 720000 := by
    intro j hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc_sq : (Ps.coeff j) ^ 2 * (2 * Δ₀) ^ (2 * j) ≤
        (40 * Δ₀ * (6 : ℝ) ^ m) ^ 2 := by
      have hc1 := hPs.2.2 j
      have hpow : (|Ps.coeff j| * (2 * Δ₀) ^ j) ^ 2 ≤ (40 * Δ₀ * (6 : ℝ) ^ m) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hc1 2
      calc (Ps.coeff j) ^ 2 * (2 * Δ₀) ^ (2 * j)
          = |Ps.coeff j| ^ 2 * ((2 * Δ₀) ^ j) ^ 2 := by
            rw [sq_abs, ← pow_mul, mul_comm j 2]
        _ = (|Ps.coeff j| * (2 * Δ₀) ^ j) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (40 * Δ₀ * (6 : ℝ) ^ m) ^ 2 := hpow
    have h2Δ_pos : (0 : ℝ) < (2 * Δ₀) ^ (2 * j) := by positivity
    have hr_bound : ∀ r ∈ Finset.Icc 1 j,
        (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          (p - 0) ^ (2 * (j - r)) / (2 * Δ₀) ^ (2 * j) ≤
        (16 : ℝ) ^ m / 720000 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
      have hrm : r ≤ m := hrj.trans hj_le
      have hsplit_pow : (2 * Δ₀) ^ (2 * j) =
          (2 * Δ₀) ^ (2 * r) * (2 * Δ₀) ^ (2 * (j - r)) := by
        rw [← pow_add]; congr 1; omega
      have hch_le : (Nat.choose j r : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
        have h1 : Nat.choose j r ≤ 2 ^ j := by
          simpa [← Nat.sum_range_choose j] using
            Finset.single_le_sum (f := fun i ↦ Nat.choose j i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hrj))
        have h2 : (Nat.choose j r : ℝ) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left h1 2
        calc (Nat.choose j r : ℝ) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := h2
          _ = (4 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
          _ ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj_le
      have hfac_m : (r.factorial : ℝ) ≤ (m : ℝ) ^ r := factorial_le_pow_self r m hrm
      have hplam : (p / lam) / (2 * Δ₀) ^ 2 ≤ (lam * Δ₀)⁻¹ := by
        have h1 : (p / lam) / (2 * Δ₀) ^ 2 ≤ (4 * Δ₀ / lam) / (4 * Δ₀ ^ 2) := by
          gcongr; linarith [show (2 * Δ₀) ^ 2 = 4 * Δ₀ ^ 2 by ring]
        have h2 : (4 * Δ₀ / lam) / (4 * Δ₀ ^ 2) = (lam * Δ₀)⁻¹ := by
          have hne1 := hlam.ne'; have hne2 := hΔ_pos.ne'; field_simp
        linarith
      have hfac_term : (r.factorial : ℝ) * ((p / lam) / (2 * Δ₀) ^ 2) ^ r ≤ 1 / 720000 := by
        have h1 : (r.factorial : ℝ) * ((p / lam) / (2 * Δ₀) ^ 2) ^ r ≤
            ((m : ℝ) / (lam * Δ₀)) ^ r := by
          calc (r.factorial : ℝ) * ((p / lam) / (2 * Δ₀) ^ 2) ^ r
              ≤ (m : ℝ) ^ r * ((lam * Δ₀)⁻¹) ^ r := by gcongr
            _ = ((m : ℝ) / (lam * Δ₀)) ^ r := by rw [← mul_pow, div_eq_mul_inv]
        have hbase : (m : ℝ) / (lam * Δ₀) ≤ 1 / 720000 := by
          rw [hlamΔ]
          calc (m : ℝ) / (14400 * Real.log (k : ℝ))
              ≤ (Real.log (k : ℝ) / 100) / (14400 * Real.log (k : ℝ)) := by gcongr
            _ = 1 / 1440000 := by
                have hne : Real.log (k : ℝ) ≠ 0 := by linarith
                field_simp; norm_num
            _ ≤ 1 / 720000 := by norm_num
        exact h1.trans ((pow_le_pow_left₀ (by positivity) hbase r).trans
          ((pow_le_pow_of_le_one (by positivity) (by norm_num) hr1).trans_eq (pow_one _)))
      have hp_pow : (p - 0) ^ (2 * (j - r)) / (2 * Δ₀) ^ (2 * (j - r)) ≤ (4 : ℝ) ^ m := by
        have hle2 : (p / (2 * Δ₀)) ^ 2 ≤ 4 := by
          have h1 : p / (2 * Δ₀) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
          nlinarith [div_nonneg hp0 (by positivity : 0 ≤ 2 * Δ₀)]
        calc (p - 0) ^ (2 * (j - r)) / (2 * Δ₀) ^ (2 * (j - r))
            = ((p / (2 * Δ₀)) ^ 2) ^ (j - r) := by
                rw [sub_zero, ← div_pow, ← pow_mul]
          _ ≤ (4 : ℝ) ^ (j - r) := pow_le_pow_left₀ (by positivity) hle2 _
          _ ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
            (p - 0) ^ (2 * (j - r)) / (2 * Δ₀) ^ (2 * j)
          = (Nat.choose j r : ℝ) ^ 2 *
              ((r.factorial : ℝ) * ((p / lam) / (2 * Δ₀) ^ 2) ^ r) *
              ((p - 0) ^ (2 * (j - r)) / (2 * Δ₀) ^ (2 * (j - r))) := by
              rw [hsplit_pow, div_pow (p / lam), ← pow_mul (2 * Δ₀) 2 r, mul_comm 2 r]
              have h2Δ : 2 * Δ₀ ≠ 0 := by positivity
              have hlam_ne : lam ≠ 0 := hlam.ne'
              field_simp
        _ ≤ (4 : ℝ) ^ m * (1 / 720000) * (4 : ℝ) ^ m := by gcongr
        _ = ((4 : ℝ) * (4 : ℝ)) ^ m / 720000 := by
            rw [mul_right_comm, ← mul_pow, mul_one_div]
        _ = (16 : ℝ) ^ m / 720000 := by norm_num
    have hsum_r : ∑ r ∈ Finset.Icc 1 j,
        (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          (p - 0) ^ (2 * (j - r)) / (2 * Δ₀) ^ (2 * j) ≤
        (m : ℝ) * ((16 : ℝ) ^ m / 720000) := by
      refine (Finset.sum_le_sum fun r hr ↦ hr_bound r hr).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by omega : j + 1 - 1 ≤ m)
    calc (Ps.coeff j) ^ 2 * ∑ r ∈ Finset.Icc 1 j,
          (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
            (p - 0) ^ (2 * (j - r))
        ≤ ((40 * Δ₀ * (6 : ℝ) ^ m) ^ 2 / (2 * Δ₀) ^ (2 * j)) *
            ∑ r ∈ Finset.Icc 1 j,
              (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
                (p - 0) ^ (2 * (j - r)) := by
            gcongr
            exact (le_div_iff₀ h2Δ_pos).mpr hc_sq
      _ = (40 * Δ₀ * (6 : ℝ) ^ m) ^ 2 *
            ∑ r ∈ Finset.Icc 1 j,
              ((Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
                (p - 0) ^ (2 * (j - r)) / (2 * Δ₀) ^ (2 * j)) := by
            rw [div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
      _ ≤ (40 * Δ₀ * (6 : ℝ) ^ m) ^ 2 * ((m : ℝ) * ((16 : ℝ) ^ m / 720000)) := by gcongr
      _ = 1600 * Δ₀ ^ 2 * (m : ℝ) * (576 : ℝ) ^ m / 720000 := by
            have h576 : ((6 : ℝ) ^ m) ^ 2 * (16 : ℝ) ^ m = (576 : ℝ) ^ m := by
              rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num
            calc (40 * Δ₀ * (6 : ℝ) ^ m) ^ 2 * ((m : ℝ) * ((16 : ℝ) ^ m / 720000))
                = 1600 * Δ₀ ^ 2 * (m : ℝ) * (((6 : ℝ) ^ m) ^ 2 * (16 : ℝ) ^ m) / 720000 := by
                  ring
              _ = _ := by rw [h576]
  have hv2 : (∑' z : ℕ, (X z - Ps.eval p) ^ 2 * (P z).toReal) ≤
      ((m : ℝ) + 1) ^ 3 * (1600 * Δ₀ ^ 2 * (576 : ℝ) ^ m / 720000) := by
    refine hv.trans ?_
    calc ((m : ℝ) + 1) * ∑ j ∈ Finset.range (m + 1),
          (Ps.coeff j) ^ 2 * ∑ r ∈ Finset.Icc 1 j,
            (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
              (p - 0) ^ (2 * (j - r))
        ≤ ((m : ℝ) + 1) * ∑ _j ∈ Finset.range (m + 1),
            (1600 * Δ₀ ^ 2 * (m : ℝ) * (576 : ℝ) ^ m / 720000) := by
            gcongr with j hj; exact hterm j hj
      _ = ((m : ℝ) + 1) ^ 2 * (m : ℝ) * (1600 * Δ₀ ^ 2 * (576 : ℝ) ^ m / 720000) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (1600 * Δ₀ ^ 2 * (576 : ℝ) ^ m / 720000) := by
            gcongr; linarith
      _ = ((m : ℝ) + 1) ^ 3 * (1600 * Δ₀ ^ 2 * (576 : ℝ) ^ m / 720000) := by ring
  have hsg := small_growth_deg7_le hk
  rw [← hm_eq] at hsg
  have hΔ_2 : Δ₀ ^ 2 =
      (14400 / 10 ^ 16) ^ 2 * η ^ 4 * (Real.log (k : ℝ)) ^ 4 / (k : ℝ) ^ 2 := by
    rw [hΔ_expr]; ring
  constructor
  · calc (∑' z : ℕ, (X z - Ps.eval p) ^ 2 * (P z).toReal)
        ≤ ((m : ℝ) + 1) ^ 3 * (1600 * Δ₀ ^ 2 * (576 : ℝ) ^ m / 720000) := hv2
      _ = (1600 / 720000 * (14400 / 10 ^ 16) ^ 2) * η ^ 4 *
            (((m : ℝ) + 1) ^ 3 * (Real.log (k : ℝ)) ^ 4 * (576 : ℝ) ^ m) / (k : ℝ) ^ 2 := by
            rw [hΔ_2]; ring
      _ ≤ (1600 / 720000 * (14400 / 10 ^ 16) ^ 2) * η ^ 4 * ((10 : ℝ) ^ (-20 : ℤ) * (k : ℝ)) /
            (k : ℝ) ^ 2 := by gcongr
      _ = (1600 / 720000 * (14400 / 10 ^ 16) ^ 2 * 10 ^ (-20 : ℤ)) * η ^ 4 *
            ((k : ℝ) / (k : ℝ) ^ 2) := by ring
      _ ≤ 10 ^ (-22 : ℤ) * η ^ 4 * (k : ℝ)⁻¹ := by
            have hkk : (k : ℝ) / (k : ℝ) ^ 2 = (k : ℝ)⁻¹ := by
              have := hk_pos.ne'; field_simp
            rw [hkk]; gcongr; norm_num
  · have hlog24 : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 4 := by
      have h1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by linarith
      have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith
      calc (Real.log (k : ℝ)) ^ 2 = (Real.log (k : ℝ)) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (Real.log (k : ℝ)) ^ 2 * (Real.log (k : ℝ)) ^ 2 := by gcongr
        _ = (Real.log (k : ℝ)) ^ 4 := by ring
    calc (∑' z : ℕ, (X z - Ps.eval p) ^ 2 * (P z).toReal)
        ≤ ((m : ℝ) + 1) ^ 3 * (1600 * Δ₀ ^ 2 * (576 : ℝ) ^ m / 720000) := hv2
      _ = (1600 / 720000) * ((m : ℝ) + 1) ^ 3 * (576 : ℝ) ^ m * Δ₀ * Δ₀ := by ring
      _ = (1600 / 720000 * 14400 / 10 ^ 16) *
            (((m : ℝ) + 1) ^ 3 * (Real.log (k : ℝ)) ^ 2 * (576 : ℝ) ^ m) *
            (k : ℝ)⁻¹ * (((k : ℝ) * Δ₀) * η ^ 2 / (k : ℝ)) := by
            nth_rw 1 [hΔ_expr]; have := hk_pos.ne'; field_simp
      _ ≤ 10 ^ (-14 : ℤ) * (((m : ℝ) + 1) ^ 3 * (Real.log (k : ℝ)) ^ 4 * (576 : ℝ) ^ m) *
            (k : ℝ)⁻¹ * (((k : ℝ) * Δ₀) * η ^ 2 / (k : ℝ)) := by
            have hc : (1600 / 720000 * 14400 / 10 ^ 16 : ℝ) ≤ 10 ^ (-14 : ℤ) := by norm_num
            gcongr
      _ = _ := by rw [hm_eq]; ring

private lemma smallBin_p_div_lam_le {k : ℕ} {η lam Δ₀ p : ℝ}
    (hη : 0 < η) (hlam : 0 < lam)
    (hlam_eq : lam = (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ)))
    (hΔ_expr : Δ₀ = 14400 * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (10 ^ 16 * (k : ℝ)))
    (hp4 : p ≤ 4 * Δ₀) (hk_pos : (0 : ℝ) < (k : ℝ))
    (h103 : (103 : ℝ) < Real.log (k : ℝ))
    (hlog4 : (Real.log (k : ℝ)) ^ 4 ≤ (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ))
    (hlog2_le_k : (Real.log (k : ℝ)) ^ 2 ≤ (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ)) :
    Δ₀ ≤ (1 / 10000 : ℝ) * η ^ 2 ∧
    Real.sqrt (4 * Δ₀ / lam) ≤ (1 / 10 ^ 17 : ℝ) * η ^ 2 ∧
    p / lam ≤ (1 / 10 ^ 46 : ℝ) * η ^ 4 * (k : ℝ)⁻¹ := by
  have hΔle : Δ₀ ≤ (1 / 10000 : ℝ) * η ^ 2 := by
    have hΔc : (14400 / 10 ^ 16 : ℝ) * 10 ^ (-20 : ℤ) ≤ 1 / 10000 := by norm_num
    calc Δ₀ = (14400 / 10 ^ 16) * η ^ 2 * ((Real.log (k : ℝ)) ^ 2 / (k : ℝ)) := by
          rw [hΔ_expr]; ring
      _ ≤ (14400 / 10 ^ 16) * η ^ 2 * 10 ^ (-20 : ℤ) := by
          gcongr; exact (div_le_iff₀ hk_pos).mpr (by linarith [hlog2_le_k])
      _ = ((14400 / 10 ^ 16 : ℝ) * 10 ^ (-20 : ℤ)) * η ^ 2 := by ring
      _ ≤ (1 / 10000 : ℝ) * η ^ 2 := by gcongr
  have hp4_lam :
      4 * Δ₀ / lam ≤ ((1 / 10 ^ 13 : ℝ) * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)) ^ 2 := by
    have heq : 4 * Δ₀ / lam =
        4 * 14400 * η ^ 4 * (Real.log (k : ℝ)) ^ 3 / (10 ^ 32 * (k : ℝ) ^ 2) := by
      rw [hΔ_expr, hlam_eq]
      have := hk_pos.ne'; have := hη.ne'; have : Real.log (k : ℝ) ≠ 0 := by linarith
      field_simp
    rw [heq]
    have hlog34 : (Real.log (k : ℝ)) ^ 3 ≤ (Real.log (k : ℝ)) ^ 4 := by
      have hlog1 : 1 ≤ Real.log (k : ℝ) := by linarith
      calc (Real.log (k : ℝ)) ^ 3 = (Real.log (k : ℝ)) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (Real.log (k : ℝ)) ^ 3 * Real.log (k : ℝ) := by gcongr
        _ = (Real.log (k : ℝ)) ^ 4 := by ring
    have hc : (4 * 14400 / (10 : ℝ) ^ 32 : ℝ) ≤ (1 / 10 ^ 13 : ℝ) ^ 2 := by norm_num
    calc 4 * 14400 * η ^ 4 * (Real.log (k : ℝ)) ^ 3 / (10 ^ 32 * (k : ℝ) ^ 2)
        = (4 * 14400 / 10 ^ 32) * (η ^ 4 * (Real.log (k : ℝ)) ^ 3 / (k : ℝ) ^ 2) := by ring
      _ ≤ (1 / 10 ^ 13 : ℝ) ^ 2 * (η ^ 4 * (Real.log (k : ℝ)) ^ 4 / (k : ℝ) ^ 2) := by gcongr
      _ = ((1 / 10 ^ 13 : ℝ) * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)) ^ 2 := by ring
  have hsqrt_4Δ_lam : Real.sqrt (4 * Δ₀ / lam) ≤ (1 / 10 ^ 17 : ℝ) * η ^ 2 := by
    have h13 : (1 / 10 ^ 13 : ℝ) * 10 ^ (-20 : ℤ) ≤ 1 / 10 ^ 17 := by norm_num
    calc Real.sqrt (4 * Δ₀ / lam)
        ≤ Real.sqrt (((1 / 10 ^ 13 : ℝ) * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hp4_lam
      _ = (1 / 10 ^ 13 : ℝ) * η ^ 2 * ((Real.log (k : ℝ)) ^ 2 / (k : ℝ)) := by
          rw [Real.sqrt_sq (by positivity)]; ring
      _ ≤ (1 / 10 ^ 13 : ℝ) * η ^ 2 * 10 ^ (-20 : ℤ) := by
          gcongr; exact (div_le_iff₀ hk_pos).mpr (by linarith [hlog2_le_k])
      _ = ((1 / 10 ^ 13 : ℝ) * 10 ^ (-20 : ℤ)) * η ^ 2 := by ring
      _ ≤ (1 / 10 ^ 17 : ℝ) * η ^ 2 := by gcongr
  have hp4_lam' : p / lam ≤ (1 / 10 ^ 46 : ℝ) * η ^ 4 * (k : ℝ)⁻¹ := by
    have hp_l : p / lam ≤ 4 * Δ₀ / lam := div_le_div_of_nonneg_right hp4 hlam.le
    have hdiv : (Real.log (k : ℝ)) ^ 4 / (k : ℝ) ≤ 10 ^ (-20 : ℤ) :=
      (div_le_iff₀ hk_pos).mpr (by linarith [hlog4])
    have h46 : (1 / 10 ^ 13 : ℝ) ^ 2 * 10 ^ (-20 : ℤ) = 1 / 10 ^ 46 := by norm_num
    calc p / lam ≤ 4 * Δ₀ / lam := hp_l
      _ ≤ ((1 / 10 ^ 13 : ℝ) * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)) ^ 2 := hp4_lam
      _ = (1 / 10 ^ 13 : ℝ) ^ 2 * η ^ 4 * ((Real.log (k : ℝ)) ^ 4 / (k : ℝ)) * (k : ℝ)⁻¹ := by
          ring
      _ ≤ (1 / 10 ^ 13 : ℝ) ^ 2 * η ^ 4 * 10 ^ (-20 : ℤ) * (k : ℝ)⁻¹ := by gcongr
      _ = ((1 / 10 ^ 13 : ℝ) ^ 2 * 10 ^ (-20 : ℤ)) * η ^ 4 * (k : ℝ)⁻¹ := by ring
      _ = (1 / 10 ^ 46 : ℝ) * η ^ 4 * (k : ℝ)⁻¹ := by rw [h46]
  exact ⟨hΔle, hsqrt_4Δ_lam, hp4_lam'⟩

private lemma smallBin_branch_le4_hp2 {k : ℕ} {η p q₀ α μA μB VarA VarB : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q₀)
    (hq0_le1 : q₀ + (k : ℝ)⁻¹ ≤ 2) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hk40_le : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hVarA_simp : α * VarA ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹)
    (hVarB_simp : (1 - α) * VarB ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹)
    (hμA_err : abs (μA - |p - q₀|) ≤ (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹))
    (hμB_4 : abs (μB - |p - q₀|) ≤ (2 / 10 ^ 17 : ℝ) * η ^ 2)
    (h1α : 1 - α ≤ ((k : ℝ) ^ 40)⁻¹) :
    let μ := α * μA + (1 - α) * μB
    abs (μ - |p - q₀|) ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) ∧
    α * VarA + (1 - α) * VarB + α * (1 - α) * (μA - μB) ^ 2 ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  intro μ
  have h1α_bias : (1 - α) * abs (μB - |p - q₀|) ≤ (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
    have hqk : (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ := by linarith
    have hc : (4 / 10 ^ 17 : ℝ) ≤ 1 / 1000 := by norm_num
    calc (1 - α) * abs (μB - |p - q₀|)
        ≤ ((k : ℝ) ^ 40)⁻¹ * ((2 / 10 ^ 17 : ℝ) * η ^ 2) := by gcongr
      _ ≤ (k : ℝ)⁻¹ * ((2 / 10 ^ 17 : ℝ) * (2 * η)) := by gcongr; nlinarith
      _ ≤ (q₀ + (k : ℝ)⁻¹) * ((4 / 10 ^ 17 : ℝ) * η) := by
          have : (k : ℝ)⁻¹ * ((2 / 10 ^ 17 : ℝ) * (2 * η)) =
              (k : ℝ)⁻¹ * ((4 / 10 ^ 17 : ℝ) * η) := by ring
          rw [this]; gcongr
      _ = (4 / 10 ^ 17 : ℝ) * (η * (q₀ + (k : ℝ)⁻¹)) := by ring
      _ ≤ (1 / 1000 : ℝ) * (η * (q₀ + (k : ℝ)⁻¹)) := by gcongr
      _ = (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
  constructor
  · have hconv : μ - |p - q₀| = α * (μA - |p - q₀|) + (1 - α) * (μB - |p - q₀|) := by
      dsimp only [μ]; ring
    rw [hconv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg (sub_nonneg.mpr hα1)]
    have hA_term : α * abs (μA - |p - q₀|) ≤ 1 * ((9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹)) :=
      mul_le_mul hα1 hμA_err (abs_nonneg _) zero_le_one
    have hp_pos : (q₀ + (k : ℝ)⁻¹) ≤ (q₀ + (k : ℝ)⁻¹ + p) := by linarith
    calc α * abs (μA - |p - q₀|) + (1 - α) * abs (μB - |p - q₀|)
        ≤ (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) + (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
          linarith
      _ = (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
      _ ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) := by gcongr
  · have hAB_diff : |μA - μB| ≤ (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) +
        (2 / 10 ^ 17 : ℝ) * η ^ 2 := by
      calc |μA - μB| = |(μA - |p - q₀|) - (μB - |p - q₀|)| := by ring_nf
        _ ≤ abs (μA - |p - q₀|) + abs (μB - |p - q₀|) := abs_sub _ _
        _ ≤ _ := add_le_add hμA_err hμB_4
    have hAB_sq : (μA - μB) ^ 2 ≤ (1 / 2500 : ℝ) * η ^ 2 := by
      have hc17 : (4 / 10 ^ 17 : ℝ) ≤ 1 / 500 := by norm_num
      have h2 : |μA - μB| ≤ (1 / 50 : ℝ) * η := by
        calc |μA - μB| ≤ (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) +
              (2 / 10 ^ 17 : ℝ) * η ^ 2 := hAB_diff
          _ ≤ (9 / 1000 : ℝ) * η * 2 + (2 / 10 ^ 17 : ℝ) * (2 * η) := by
              gcongr; nlinarith
          _ = (9 / 500 : ℝ) * η + (4 / 10 ^ 17 : ℝ) * η := by ring
          _ ≤ (9 / 500 : ℝ) * η + (1 / 500 : ℝ) * η := by gcongr
          _ = (1 / 50 : ℝ) * η := by ring
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      linarith [sq_abs (μA - μB), show ((1 / 50 : ℝ) * η) ^ 2 = (1 / 2500 : ℝ) * η ^ 2 by ring]
    have h3 : α * (1 - α) * (μA - μB) ^ 2 ≤ (1 / 2500 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
      calc α * (1 - α) * (μA - μB) ^ 2
          ≤ 1 * ((k : ℝ) ^ 40)⁻¹ * ((1 / 2500 : ℝ) * η ^ 2) := by gcongr
        _ ≤ (k : ℝ)⁻¹ * ((1 / 2500 : ℝ) * η ^ 2) := by rw [one_mul]; gcongr
        _ = (1 / 2500 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
    have hpos_k : (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith
    calc α * VarA + (1 - α) * VarB + α * (1 - α) * (μA - μB) ^ 2
        ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ + (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ +
          (1 / 2500 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by linarith
      _ = (6 / 10000 : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by ring
      _ ≤ (1 / 1000 : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by
          have : (0 : ℝ) ≤ η ^ 2 * (k : ℝ)⁻¹ := by positivity
          nlinarith
      _ = (1 / 1000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
      _ ≤ (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by gcongr

private lemma smallBin_branch_le4_gt2 {k : ℕ} {η lam p q₀ α μA μB VarA VarB : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hlam : 0 < lam) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q₀)
    (hq0_le1 : q₀ + (k : ℝ)⁻¹ ≤ 2) (hk_pos : (0 : ℝ) < (k : ℝ)) (hk_inv : (k : ℝ)⁻¹ ≤ 1)
    (hk40_le2 : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹ ^ 2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hVarA_simp : α * VarA ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹)
    (hVarB_simp : (1 - α) * VarB ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹)
    (hμA_err : abs (μA - |p - q₀|) ≤ (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹))
    (hp4_lam' : p / lam ≤ (1 / 10 ^ 46 : ℝ) * η ^ 4 * (k : ℝ)⁻¹)
    (hμB_flip : abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (((k : ℝ) ^ 40)⁻¹ * (p / lam))) :
    let μ := α * μA + (1 - α) * μB
    abs (μ - |p - q₀|) ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) ∧
    α * VarA + (1 - α) * VarB + α * (1 - α) * (μA - μB) ^ 2 ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  intro μ
  have hμB_tight : abs (μB - |p - q₀|) ≤ (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
    have hsq_le : ((k : ℝ) ^ 40)⁻¹ * (p / lam) ≤
        ((1 / 4000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) ^ 2 := by
      have h46c : (1 / 10 ^ 46 : ℝ) ≤ (1 / 4000 : ℝ) ^ 2 := by norm_num
      calc ((k : ℝ) ^ 40)⁻¹ * (p / lam)
          ≤ (k : ℝ)⁻¹ ^ 2 * ((1 / 10 ^ 46 : ℝ) * η ^ 4 * (k : ℝ)⁻¹) := by gcongr
        _ ≤ (k : ℝ)⁻¹ ^ 2 * ((1 / 10 ^ 46 : ℝ) * η ^ 4 * 1) := by gcongr
        _ = (1 / 10 ^ 46 : ℝ) * (η ^ 4 * (k : ℝ)⁻¹ ^ 2) := by ring
        _ ≤ (1 / 4000 : ℝ) ^ 2 * (η ^ 4 * (k : ℝ)⁻¹ ^ 2) := by gcongr
        _ = ((1 / 4000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) ^ 2 := by ring
    have hqk : (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ := by linarith
    calc abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (((k : ℝ) ^ 40)⁻¹ * (p / lam)) := hμB_flip
      _ ≤ 2 * Real.sqrt (((1 / 4000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) ^ 2) := by gcongr
      _ = 2 * ((1 / 4000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) := by rw [Real.sqrt_sq (by positivity)]
      _ ≤ 2 * ((1 / 4000 : ℝ) * (2 * η) * (q₀ + (k : ℝ)⁻¹)) := by gcongr; nlinarith
      _ = (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
  constructor
  · have hconv : μ - |p - q₀| = α * (μA - |p - q₀|) + (1 - α) * (μB - |p - q₀|) := by
      dsimp only [μ]; ring
    rw [hconv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg (sub_nonneg.mpr hα1)]
    have hA_term : α * abs (μA - |p - q₀|) ≤ 1 * ((9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹)) :=
      mul_le_mul hα1 hμA_err (abs_nonneg _) zero_le_one
    have hB_term : (1 - α) * abs (μB - |p - q₀|) ≤ 1 * ((1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹)) :=
      mul_le_mul (by linarith) hμB_tight (abs_nonneg _) zero_le_one
    have hp_pos : q₀ + (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ + p := by linarith
    calc α * abs (μA - |p - q₀|) + (1 - α) * abs (μB - |p - q₀|)
        ≤ (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) + (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
          linarith
      _ = (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
      _ ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) := by gcongr
  · have hAB_diff : |μA - μB| ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
      calc |μA - μB| = |(μA - |p - q₀|) - (μB - |p - q₀|)| := by ring_nf
        _ ≤ abs (μA - |p - q₀|) + abs (μB - |p - q₀|) := abs_sub _ _
        _ ≤ (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) + (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) :=
            add_le_add hμA_err hμB_tight
        _ = (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
    have hAB_sq : (μA - μB) ^ 2 ≤ (2 / 10000 : ℝ) * η ^ 2 * (q₀ + (k : ℝ)⁻¹) := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) hAB_diff 2
      have hq0_le2 : (q₀ + (k : ℝ)⁻¹) ^ 2 ≤ 2 * (q₀ + (k : ℝ)⁻¹) := by
        nlinarith [show 0 ≤ q₀ + (k : ℝ)⁻¹ by positivity]
      calc (μA - μB) ^ 2 = |μA - μB| ^ 2 := (sq_abs _).symm
        _ ≤ ((1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹)) ^ 2 := h3
        _ = (1 / 10000 : ℝ) * η ^ 2 * (q₀ + (k : ℝ)⁻¹) ^ 2 := by ring
        _ ≤ (1 / 10000 : ℝ) * η ^ 2 * (2 * (q₀ + (k : ℝ)⁻¹)) := by gcongr
        _ = (2 / 10000 : ℝ) * η ^ 2 * (q₀ + (k : ℝ)⁻¹) := by ring
    have h3 : α * (1 - α) * (μA - μB) ^ 2 ≤ (2 / 10000 : ℝ) * η ^ 2 * (q₀ + (k : ℝ)⁻¹) := by
      have hαprod : α * (1 - α) ≤ 1 :=
        (mul_le_mul hα1 (by linarith) (by linarith) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul hαprod hAB_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hpos_kq : (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith
    have hpos_qk : q₀ + (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith
    have h1 : α * VarA ≤ (1 / 10000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
      hVarA_simp.trans (by gcongr)
    have h2 : (1 - α) * VarB ≤ (1 / 10000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
      hVarB_simp.trans (by gcongr)
    have h3' : α * (1 - α) * (μA - μB) ^ 2 ≤ (2 / 10000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
      h3.trans (by gcongr)
    have htot : 0 ≤ η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by positivity
    linarith

private lemma smallBin_branch_le4 {k : ℕ} {η lam Δ₀ p q₀ α μA μB VarA VarB : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hlam : 0 < lam)
    (hlam_eq : lam = (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ)))
    (hΔ_expr : Δ₀ = 14400 * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (10 ^ 16 * (k : ℝ)))
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q₀) (hqΔ : q₀ ≤ Δ₀) (hp4 : p ≤ 4 * Δ₀)
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hk_inv : (k : ℝ)⁻¹ ≤ 1)
    (h103 : (103 : ℝ) < Real.log (k : ℝ))
    (hlog4 : (Real.log (k : ℝ)) ^ 4 ≤ (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ))
    (hlog2_le_k : (Real.log (k : ℝ)) ^ 2 ≤ (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ))
    (hk40_le : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹)
    (hk40_le2 : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹ ^ 2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hVarA_le : VarA ≤ 10 ^ (-22 : ℤ) * η ^ 4 * (k : ℝ)⁻¹) (hVarA_nn : 0 ≤ VarA)
    (hVarB_le : VarB ≤ p / lam) (hVarB_nn : 0 ≤ VarB)
    (hμA_err : abs (μA - |p - q₀|) ≤ (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹))
    (hμB_uncond : abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (p / lam))
    (hα_cov : p ≤ 2 * Δ₀ → 1 - α ≤ ((k : ℝ) ^ 40)⁻¹)
    (hμB_flip : 2 * Δ₀ < p → abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (((k : ℝ) ^ 40)⁻¹ * (p / lam))) :
    let μ := α * μA + (1 - α) * μB
    abs (μ - |p - q₀|) ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) ∧
    α * VarA + (1 - α) * VarB + α * (1 - α) * (μA - μB) ^ 2 ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  have hb := smallBin_p_div_lam_le hη hlam hlam_eq hΔ_expr hp4 hk_pos h103 hlog4 hlog2_le_k
  have h10_22 : (4 : ℝ) * 10 ^ (-22 : ℤ) ≤ 1 / 10000 := by norm_num
  have hη2_le : η ^ 2 ≤ 4 := by nlinarith [hη.le, hη2]
  have hη4_le : η ^ 4 ≤ 4 * η ^ 2 := by
    rw [show η ^ 4 = η ^ 2 * η ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hη2_le (sq_nonneg η)
  have hq0_le1 : q₀ + (k : ℝ)⁻¹ ≤ 2 := by
    have h4Δ : 4 * Δ₀ ≤ 1 := by nlinarith [hb.1]
    linarith [hqΔ, hk_inv]
  have hμB_4 : abs (μB - |p - q₀|) ≤ (2 / 10 ^ 17 : ℝ) * η ^ 2 := by
    calc abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (p / lam) := hμB_uncond
      _ ≤ 2 * Real.sqrt (4 * Δ₀ / lam) := by gcongr
      _ ≤ 2 * ((1 / 10 ^ 17 : ℝ) * η ^ 2) := by gcongr; exact hb.2.1
      _ = (2 / 10 ^ 17 : ℝ) * η ^ 2 := by ring
  have hp4_lam_simp : p / lam ≤ (1 / 40000 : ℝ) * η ^ 4 * (k : ℝ)⁻¹ := by
    have h46s : (1 / 10 ^ 46 : ℝ) ≤ 1 / 40000 := by norm_num
    exact hb.2.2.trans (by gcongr)
  have hVarA_simp : α * VarA ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
    calc α * VarA ≤ 1 * (10 ^ (-22 : ℤ) * η ^ 4 * (k : ℝ)⁻¹) :=
          mul_le_mul hα1 hVarA_le hVarA_nn zero_le_one
      _ = (4 * 10 ^ (-22 : ℤ) : ℝ) * (η ^ 4 / 4) * (k : ℝ)⁻¹ := by ring
      _ ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
          have h1 : η ^ 4 / 4 ≤ η ^ 2 := by linarith
          gcongr
  have hVarB_simp : (1 - α) * VarB ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
    calc (1 - α) * VarB ≤ 1 * ((1 / 40000 : ℝ) * η ^ 4 * (k : ℝ)⁻¹) :=
          mul_le_mul (by linarith) (hVarB_le.trans hp4_lam_simp) hVarB_nn zero_le_one
      _ ≤ 1 * ((1 / 40000 : ℝ) * (4 * η ^ 2) * (k : ℝ)⁻¹) := by gcongr
      _ = (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  by_cases hp2 : p ≤ 2 * Δ₀
  · exact smallBin_branch_le4_hp2 hη hη2 hp0 hq0 hq0_le1 hk_pos hk40_le hα0 hα1 hVarA_simp
      hVarB_simp hμA_err hμB_4 (hα_cov hp2)
  · push Not at hp2
    exact smallBin_branch_le4_gt2 hη hη2 hlam hp0 hq0 hq0_le1 hk_pos hk_inv hk40_le2 hα0 hα1
      hVarA_simp hVarB_simp hμA_err hb.2.2 (hμB_flip hp2)

private lemma smallBin_gt4_exp_bounds {k : ℕ} {η lam p q₀ α μA M₁ : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hlam : 0 < lam) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q₀) (hq_le_p : q₀ ≤ p)
    (hk40_le : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹)
    (hk39_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)
    (hk38_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 2 ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)
    (hinv_lam_le : lam⁻¹ ≤ 10 ^ (-16 : ℤ) * η ^ 2)
    (hM₁ : 0 < M₁) (hM₁_le : M₁ ≤ 10 ^ (-30 : ℤ) * η ^ 2 * (k : ℝ))
    (hα0 : 0 ≤ α) (hμA_abs : |μA| ≤ M₁)
    (hα_exp : α ≤ ((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 256) * lam * p)) :
    α * p ^ 2 ≤ (1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ ∧
    α * M₁ ^ 2 ≤ (1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ ∧
    α * abs (μA - |p - q₀|) ≤ (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹ := by
  have hη2_le : η ^ 2 ≤ 4 := by nlinarith [hη.le, hη2]
  have hη4_le : η ^ 4 ≤ 4 * η ^ 2 := by
    rw [show η ^ 4 = η ^ 2 * η ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hη2_le (sq_nonneg η)
  have hα_le : α ≤ ((k : ℝ) ^ 40)⁻¹ := by
    refine hα_exp.trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.exp_le_one_iff.mpr (by nlinarith [hlam.le, hp0])
  have ha_pos : 0 < (3 / 256 : ℝ) * lam := by positivity
  have hαp : α * p ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
    have hm1 : p * Real.exp (-(3 / 256) * lam * p) ≤ 256 / (3 * lam) := by
      calc p * Real.exp (-(3 / 256) * lam * p)
          = p * Real.exp (-((3 / 256 : ℝ) * lam) * p) := by ring_nf
        _ ≤ 1 / ((3 / 256 : ℝ) * lam) := mul_exp_neg_le ha_pos hp0
        _ = 256 / (3 * lam) := by ring
    have hc : (256 : ℝ) / 3 * 10 ^ (-16 : ℤ) ≤ 1 / 10000 := by norm_num
    calc α * p ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 256) * lam * p)) * p := by gcongr
      _ = ((k : ℝ) ^ 40)⁻¹ * (p * Real.exp (-(3 / 256) * lam * p)) := by ring
      _ ≤ ((k : ℝ) ^ 40)⁻¹ * (256 / (3 * lam)) := by gcongr
      _ ≤ (k : ℝ)⁻¹ * (256 / 3 * (10 ^ (-16 : ℤ) * η ^ 2)) := by
          have heq : 256 / (3 * lam) = (256 / 3) * lam⁻¹ := by ring
          rw [heq]; gcongr
      _ = ((256 : ℝ) / 3 * 10 ^ (-16 : ℤ)) * (η ^ 2 * (k : ℝ)⁻¹) := by ring
      _ ≤ (1 / 10000 : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by gcongr
      _ = (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have hαp2 : α * p ^ 2 ≤ (1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
    have hm2 : p ^ 2 * Real.exp (-(3 / 256) * lam * p) ≤ 2 * (256 / (3 * lam)) ^ 2 := by
      calc p ^ 2 * Real.exp (-(3 / 256) * lam * p)
          = p ^ 2 * Real.exp (-((3 / 256 : ℝ) * lam) * p) := by ring_nf
        _ ≤ 2 / ((3 / 256 : ℝ) * lam) ^ 2 := sq_mul_exp_neg_le ha_pos hp0
        _ = 2 * (256 / (3 * lam)) ^ 2 := by ring
    have hlam2 : (256 / (3 * lam)) ^ 2 ≤ (256 / 3 * (10 ^ (-16 : ℤ) * η ^ 2)) ^ 2 := by
      have : 256 / (3 * lam) ≤ 256 / 3 * (10 ^ (-16 : ℤ) * η ^ 2) := by
        rw [show 256 / (3 * lam) = (256 / 3) * lam⁻¹ by ring]; gcongr
      exact pow_le_pow_left₀ (by positivity) this 2
    have hc : 8 * (256 / 3 * (10 : ℝ) ^ (-16 : ℤ)) ^ 2 ≤ 1 / 100000 := by norm_num
    calc α * p ^ 2 ≤ (((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 256) * lam * p)) * p ^ 2 := by gcongr
      _ = ((k : ℝ) ^ 40)⁻¹ * (p ^ 2 * Real.exp (-(3 / 256) * lam * p)) := by ring
      _ ≤ ((k : ℝ) ^ 40)⁻¹ * (2 * (256 / (3 * lam)) ^ 2) := by gcongr
      _ ≤ (k : ℝ)⁻¹ * (2 * (256 / 3 * 10 ^ (-16 : ℤ)) ^ 2 * η ^ 4) := by
          refine mul_le_mul hk40_le (by linarith [hlam2,
            show (256 / 3 * (10 ^ (-16 : ℤ) * η ^ 2)) ^ 2 =
              (256 / 3 * 10 ^ (-16 : ℤ)) ^ 2 * η ^ 4 by ring]) (by positivity) (by positivity)
      _ ≤ (k : ℝ)⁻¹ * (2 * (256 / 3 * 10 ^ (-16 : ℤ)) ^ 2 * (4 * η ^ 2)) := by gcongr
      _ = (8 * (256 / 3 * (10 : ℝ) ^ (-16 : ℤ)) ^ 2) * (η ^ 2 * (k : ℝ)⁻¹) := by ring
      _ ≤ (1 / 100000 : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by gcongr
      _ = (1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have hαM₁ : α * M₁ ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
    have hc : (10 : ℝ) ^ (-30 : ℤ) * 10 ^ (-40 : ℤ) ≤ 1 / 10000 := by norm_num
    calc α * M₁ ≤ ((k : ℝ) ^ 40)⁻¹ * (10 ^ (-30 : ℤ) * η ^ 2 * (k : ℝ)) := by gcongr
      _ = 10 ^ (-30 : ℤ) * η ^ 2 * (((k : ℝ) ^ 40)⁻¹ * (k : ℝ)) := by ring
      _ ≤ 10 ^ (-30 : ℤ) * η ^ 2 * (10 ^ (-40 : ℤ) * (k : ℝ)⁻¹) := by gcongr
      _ = ((10 : ℝ) ^ (-30 : ℤ) * 10 ^ (-40 : ℤ)) * (η ^ 2 * (k : ℝ)⁻¹) := by ring
      _ ≤ (1 / 10000 : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by gcongr
      _ = (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have hαM₁2 : α * M₁ ^ 2 ≤ (1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
    have hc : 4 * (10 : ℝ) ^ (-60 : ℤ) * 10 ^ (-40 : ℤ) ≤ 1 / 100000 := by norm_num
    calc α * M₁ ^ 2 ≤ ((k : ℝ) ^ 40)⁻¹ * (10 ^ (-30 : ℤ) * η ^ 2 * (k : ℝ)) ^ 2 := by
          exact mul_le_mul hα_le (pow_le_pow_left₀ hM₁.le hM₁_le 2) (sq_nonneg _) (by positivity)
      _ = 10 ^ (-60 : ℤ) * η ^ 4 * (((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 2) := by norm_num; ring
      _ ≤ 10 ^ (-60 : ℤ) * (4 * η ^ 2) * (10 ^ (-40 : ℤ) * (k : ℝ)⁻¹) := by gcongr
      _ = (4 * (10 : ℝ) ^ (-60 : ℤ) * 10 ^ (-40 : ℤ)) * (η ^ 2 * (k : ℝ)⁻¹) := by ring
      _ ≤ (1 / 100000 : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by gcongr
      _ = (1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have hpq_le_p : |p - q₀| ≤ p := by rw [abs_of_nonneg (by linarith)]; linarith
  have hα_μA_err : α * abs (μA - |p - q₀|) ≤ (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹ := by
    have h1 : abs (μA - |p - q₀|) ≤ M₁ + p := by
      calc abs (μA - |p - q₀|) ≤ |μA| + |p - q₀| := by simpa using abs_sub μA (|p - q₀|)
        _ ≤ M₁ + p := add_le_add hμA_abs hpq_le_p
    calc α * abs (μA - |p - q₀|) ≤ α * M₁ + α * p := by
          have := mul_le_mul_of_nonneg_left h1 hα0; linarith
      _ ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ + (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
          linarith
      _ = (2 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
      _ ≤ (2 / 10000 : ℝ) * (2 * η) * (k : ℝ)⁻¹ := by gcongr; nlinarith
      _ ≤ (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹ := by
          have : 0 ≤ η * (k : ℝ)⁻¹ := by positivity
          nlinarith
  exact ⟨hαp2, hαM₁2, hα_μA_err⟩

private lemma smallBin_branch_gt4_var {k : ℕ} {η p q₀ α μA μB M₁ VarA VarB : ℝ}
    (hη : 0 < η) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q₀) (hq_le_p : q₀ ≤ p)
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hk_inv : (k : ℝ)⁻¹ ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hμA_abs : |μA| ≤ M₁)
    (hVarA_uncond : VarA ≤ 4 * M₁ ^ 2)
    (hVarB_clean : VarB ≤ (1 / 10000 : ℝ) * η ^ 2 * p) (hVarB_nn : 0 ≤ VarB)
    (hμB_clean : abs (μB - |p - q₀|) ≤ (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹)
    (hαp2 : α * p ^ 2 ≤ (1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹)
    (hαM₁2 : α * M₁ ^ 2 ≤ (1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) :
    α * VarA + (1 - α) * VarB + α * (1 - α) * (μA - μB) ^ 2 ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  have hpq_le_p : |p - q₀| ≤ p := by rw [abs_of_nonneg (by linarith)]; linarith
  have hμB_abs : |μB| ≤ p + (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹ := by
    have h1 := abs_sub_abs_le_abs_sub μB |p - q₀|
    rw [abs_abs] at h1
    linarith
  have hAB_sq_pt : (μA - μB) ^ 2 ≤
      2 * p ^ 2 + 4 * M₁ ^ 2 + 4 * ((1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) ^ 2 := by
    have h1 : |μA - μB| ≤ p + (M₁ + (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) := by
      calc |μA - μB| ≤ |μA| + |μB| := abs_sub _ _
        _ ≤ M₁ + (p + (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) := add_le_add hμA_abs hμB_abs
        _ = _ := by ring
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (p + (M₁ + (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹)) ^ 2 ≤
        2 * p ^ 2 + 2 * (M₁ + (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) ^ 2 := by
      nlinarith [sq_nonneg (p - (M₁ + (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹))]
    have h4 : (M₁ + (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) ^ 2 ≤
        2 * M₁ ^ 2 + 2 * ((1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) ^ 2 := by
      nlinarith [sq_nonneg (M₁ - (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹)]
    linarith [sq_abs (μA - μB)]
  have h1 : α * VarA ≤ (4 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
    have h4M : 4 * (α * M₁ ^ 2) ≤ 4 * ((1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hαM₁2 (by norm_num)
    calc α * VarA ≤ α * (4 * M₁ ^ 2) := mul_le_mul_of_nonneg_left hVarA_uncond hα0
      _ = 4 * (α * M₁ ^ 2) := by ring
      _ ≤ 4 * ((1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) := h4M
      _ = (4 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have h2 : (1 - α) * VarB ≤ (1 / 10000 : ℝ) * η ^ 2 * p :=
    (mul_le_mul (by linarith) hVarB_clean hVarB_nn zero_le_one).trans_eq (one_mul _)
  have h3 : α * (1 - α) * (μA - μB) ^ 2 ≤ (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
    have hc_sq : α * ((1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) ^ 2 ≤
        (1 / 1000000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
      calc α * ((1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) ^ 2
          ≤ 1 * ((1 / 1000000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ ^ 2) := by
            refine mul_le_mul hα1 ?_ (by positivity) zero_le_one
            ring_nf; rfl
        _ ≤ (1 / 1000000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ * 1) := by
            rw [one_mul, sq ((k : ℝ)⁻¹)]; gcongr
        _ = (1 / 1000000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
    calc α * (1 - α) * (μA - μB) ^ 2
        ≤ α * 1 * (μA - μB) ^ 2 := by gcongr; linarith
      _ = α * (μA - μB) ^ 2 := by ring
      _ ≤ α * (2 * p ^ 2 + 4 * M₁ ^ 2 +
            4 * ((1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) ^ 2) := by gcongr
      _ = 2 * (α * p ^ 2) + 4 * (α * M₁ ^ 2) +
            4 * (α * ((1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) ^ 2) := by ring
      _ ≤ 2 * ((1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) +
            4 * ((1 / 100000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) +
            4 * ((1 / 1000000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hαp2 (by norm_num))
            (mul_le_mul_of_nonneg_left hαM₁2 (by norm_num)))
            (mul_le_mul_of_nonneg_left hc_sq (by norm_num))
      _ = (64 / 1000000 : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by ring
      _ ≤ (1 / 10000 : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 / 10000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have hk_inv_nn : 0 ≤ (k : ℝ)⁻¹ := by positivity
  have hk_tot : (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith
  have hp_tot : p ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith
  have htot : 0 ≤ η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by positivity
  have h1' : α * VarA ≤ (4 / 100000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
    h1.trans (by gcongr)
  have h2' : (1 - α) * VarB ≤ (1 / 10000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
    h2.trans (by gcongr)
  have h3' : α * (1 - α) * (μA - μB) ^ 2 ≤ (1 / 10000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
    h3.trans (by gcongr)
  calc α * VarA + (1 - α) * VarB + α * (1 - α) * (μA - μB) ^ 2
      ≤ (4 / 100000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) +
        (1 / 10000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) +
        (1 / 10000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
        add_le_add (add_le_add h1' h2') h3'
    _ = (24 / 100000 : ℝ) * (η ^ 2 * ((k : ℝ)⁻¹ + p + q₀)) := by ring
    _ ≤ (1 / 1000 : ℝ) * (η ^ 2 * ((k : ℝ)⁻¹ + p + q₀)) :=
        mul_le_mul_of_nonneg_right (by norm_num) htot
    _ = (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by ring

private lemma smallBin_branch_gt4 {k : ℕ} {η lam Δ₀ p q₀ α μA μB M₁ VarA VarB : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hlam : 0 < lam)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q₀) (hqΔ : q₀ ≤ Δ₀) (hp4 : 4 * Δ₀ < p)
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hk_inv : (k : ℝ)⁻¹ ≤ 1)
    (hk40_le : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹)
    (hk39_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)
    (hk38_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 2 ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)
    (hinv_lam_le : lam⁻¹ ≤ 10 ^ (-16 : ℤ) * η ^ 2)
    (hM₁ : 0 < M₁) (hM₁_le : M₁ ≤ 10 ^ (-30 : ℤ) * η ^ 2 * (k : ℝ))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hμA_abs : |μA| ≤ M₁)
    (hVarA_uncond : VarA ≤ 4 * M₁ ^ 2) (hVarB_le : VarB ≤ p / lam) (hVarB_nn : 0 ≤ VarB)
    (hp_lam_le : p / lam ≤ 10 ^ (-16 : ℤ) * η ^ 2 * p)
    (hα_exp : α ≤ ((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 256) * lam * p))
    (hμB_tight : abs (μB - |p - q₀|) ≤ 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹) :
    let μ := α * μA + (1 - α) * μB
    abs (μ - |p - q₀|) ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) ∧
    α * VarA + (1 - α) * VarB + α * (1 - α) * (μA - μB) ^ 2 ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  intro μ
  have hq_le_p : q₀ ≤ p := by
    have : 0 ≤ Δ₀ := by linarith [hq0, hqΔ]
    linarith [hqΔ, hp4]
  have hexp := smallBin_gt4_exp_bounds hη hη2 hlam hp0 hq0 hq_le_p hk40_le hk39_le hk38_le
    hinv_lam_le hM₁ hM₁_le hα0 hμA_abs hα_exp
  have hμB_clean : abs (μB - |p - q₀|) ≤ (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹ := by
    have hc : (2 : ℝ) * 10 ^ (-8 : ℤ) ≤ 1 / 1000 := by norm_num
    calc abs (μB - |p - q₀|) ≤ (2 * 10 ^ (-8 : ℤ) : ℝ) * (η * (k : ℝ)⁻¹) := by
          linarith [hμB_tight]
      _ ≤ (1 / 1000 : ℝ) * (η * (k : ℝ)⁻¹) := by gcongr
      _ = (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹ := by ring
  have hp_lam_clean : p / lam ≤ (1 / 10000 : ℝ) * η ^ 2 * p := by
    have hc : (10 : ℝ) ^ (-16 : ℤ) ≤ 1 / 10000 := by norm_num
    calc p / lam ≤ (10 ^ (-16 : ℤ) : ℝ) * (η ^ 2 * p) := by linarith [hp_lam_le]
      _ ≤ (1 / 10000 : ℝ) * (η ^ 2 * p) := by gcongr
      _ = (1 / 10000 : ℝ) * η ^ 2 * p := by ring
  constructor
  · have hconv : μ - |p - q₀| = α * (μA - |p - q₀|) + (1 - α) * (μB - |p - q₀|) := by
      dsimp only [μ]; ring
    rw [hconv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg (sub_nonneg.mpr hα1)]
    have hB_term : (1 - α) * abs (μB - |p - q₀|) ≤ 1 * ((1 / 1000 : ℝ) * η * (k : ℝ)⁻¹) :=
      mul_le_mul (by linarith) hμB_clean (abs_nonneg _) zero_le_one
    have hpos : (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ + p := by linarith
    have heta : 0 ≤ η * (k : ℝ)⁻¹ := by positivity
    calc α * abs (μA - |p - q₀|) + (1 - α) * abs (μB - |p - q₀|)
        ≤ (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹ + (1 / 1000 : ℝ) * η * (k : ℝ)⁻¹ := by
          linarith [hexp.2.2]
      _ ≤ (1 / 100 : ℝ) * η * (k : ℝ)⁻¹ := by nlinarith
      _ ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) := by gcongr
  · exact smallBin_branch_gt4_var hη hp0 hq0 hq_le_p hk_pos hk_inv hα0 hα1 hμA_abs
      hVarA_uncond (hVarB_le.trans hp_lam_clean) hVarB_nn hμB_clean hexp.1 hexp.2.1

private lemma smallBin_emp_varB_le {lam p q₀ : ℝ} (hlam : 0 < lam) (hp0 : 0 ≤ p) :
    let P := poissonPMF (lam * p) (mul_nonneg hlam.le hp0)
    let B : ℕ → ℝ := fun z ↦ |(z : ℝ) / lam - q₀|
    let μB := ∑' z : ℕ, B z * (P z).toReal
    (∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal) ≤ p / lam := by
  intro P B μB
  have hP0 := poisson_summable_one (mul_nonneg hlam.le hp0)
  change Summable (fun z : ℕ ↦ (P z).toReal) at hP0
  have hP1 := poisson_tsum_one (mul_nonneg hlam.le hp0)
  change ∑' z : ℕ, (P z).toReal = 1 at hP1
  have hem := emp_poisson_moments hlam hp0 (q₀ := q₀)
  have hBs : Summable (fun z : ℕ ↦ |B z| * (P z).toReal) := by
    simpa [B, abs_abs] using hem.2.1
  have hB2_noabs : Summable (fun z : ℕ ↦ (B z) ^ 2 * (P z).toReal) := by
    simpa [B] using hem.2.2.1
  have hBs_noabs : Summable (fun z : ℕ ↦ B z * (P z).toReal) :=
    Summable.of_norm_bounded hBs fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hid : (∑' z : ℕ, (B z - |p - q₀|) ^ 2 * (P z).toReal) =
      (∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal) + (μB - |p - q₀|) ^ 2 := by
    have heq : (fun z : ℕ ↦ (B z - |p - q₀|) ^ 2 * (P z).toReal) =
        fun z : ℕ ↦ (B z - μB) ^ 2 * (P z).toReal +
          2 * (μB - |p - q₀|) * (B z * (P z).toReal) +
          ((|p - q₀| - μB) ^ 2 - 2 * μB * (μB - |p - q₀|)) * (P z).toReal := by ext z; ring
    have hB_sub_s : Summable (fun z : ℕ ↦ (B z - μB) ^ 2 * (P z).toReal) := by
      have heq' : (fun z : ℕ ↦ (B z - μB) ^ 2 * (P z).toReal) =
          fun z : ℕ ↦ (B z) ^ 2 * (P z).toReal - 2 * μB * (B z * (P z).toReal) +
            μB ^ 2 * (P z).toReal := by ext z; ring
      rw [heq']; exact ((hB2_noabs.sub (hBs_noabs.mul_left _)).add (hP0.mul_left _))
    rw [heq, (hB_sub_s.add (hBs_noabs.mul_left _)).tsum_add (hP0.mul_left _),
      hB_sub_s.tsum_add (hBs_noabs.mul_left _), tsum_mul_left, tsum_mul_left, hP1]
    change (∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal) + 2 * (μB - |p - q₀|) * μB +
      ((|p - q₀| - μB) ^ 2 - 2 * μB * (μB - |p - q₀|)) * 1 = _
    ring
  have hpt_le : (∑' z : ℕ, (B z - |p - q₀|) ^ 2 * (P z).toReal) ≤ p / lam := by
    have hsub_s : Summable (fun z : ℕ ↦ (B z - |p - q₀|) ^ 2 * (P z).toReal) := by
      have heq' : (fun z : ℕ ↦ (B z - |p - q₀|) ^ 2 * (P z).toReal) =
          fun z : ℕ ↦ (B z) ^ 2 * (P z).toReal - 2 * |p - q₀| * (B z * (P z).toReal) +
            |p - q₀| ^ 2 * (P z).toReal := by ext z; ring
      rw [heq']; exact ((hB2_noabs.sub (hBs_noabs.mul_left _)).add (hP0.mul_left _))
    rw [← hem.2.2.2]
    refine hsub_s.tsum_le_tsum (fun z ↦ ?_) hem.1
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    have htri : |(B z - |p - q₀|)| ≤ |(z : ℝ) / lam - p| := by
      simpa [B, sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub ((z : ℝ) / lam - q₀) (p - q₀)
    have hsq := sq_le_sq' (abs_le.mp htri).1 (abs_le.mp htri).2
    linarith [sq_abs (B z - |p - q₀|), sq_abs ((z : ℝ) / lam - p)]
  calc (∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal)
      ≤ (∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal) + (μB - |p - q₀|) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
    _ = ∑' z : ℕ, (B z - |p - q₀|) ^ 2 * (P z).toReal := hid.symm
    _ ≤ p / lam := hpt_le

private lemma smallBin_small_branch_bounds {k m : ℕ} (hk : 2 ^ 150 ≤ k) {η lam Δ₀ p q₀ : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2)
    (hlam_eq : lam = (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ)))
    (hm_eq : m = Nat.floor (Real.log (k : ℝ) / 100))
    (hΔ_eq : Δ₀ = (14400 : ℝ) * Real.log (k : ℝ) / lam)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q₀) (hqΔ : q₀ ≤ Δ₀) (hp4 : p ≤ 4 * Δ₀) :
    let P := poissonPMF (lam * p) (mul_nonneg (by
      have h103 := log_ge_103_of_ge_pow150 hk
      have _ : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
      rw [hlam_eq]; positivity) hp0)
    let Ps := smallBinPoly m Δ₀ q₀
    let M₁ := (k : ℝ) * Δ₀
    let X : ℕ → ℝ := fun z ↦ ∑ j ∈ Finset.range (m + 1), Ps.coeff j * shiftedDescEst lam 0 j z
    let A : ℕ → ℝ := fun z ↦ clamp M₁ (X z)
    let μA := ∑' z : ℕ, A z * (P z).toReal
    (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal) ≤ 10 ^ (-22 : ℤ) * η ^ 4 * (k : ℝ)⁻¹ ∧
    abs (μA - |p - q₀|) ≤ (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
  classical
  intro P Ps M₁ X A μA
  have h103 := log_ge_103_of_ge_pow150 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
  have hk_ge45 : (10 : ℝ) ^ 45 ≤ (k : ℝ) := k_ge_pow10_45 hk
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ_eq]; positivity
  have hm_bds := m_bounds_of_ge_pow150 hk
  have hm1 : 1 ≤ m := hm_eq ▸ hm_bds.1
  have hm_ge : Real.log (k : ℝ) / 200 ≤ (m : ℝ) := hm_eq ▸ hm_bds.2.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hM₁ : 0 < M₁ := by positivity
  have hΔ_expr : Δ₀ = 14400 * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (10 ^ 16 * (k : ℝ)) := by
    rw [hΔ_eq, hlam_eq]
    have hk_ne := hk_pos.ne'; have hlog_ne : Real.log (k : ℝ) ≠ 0 := by linarith
    have hη_ne := hη.ne'; field_simp
  have hPs := smallBinPoly_spec hΔ_pos hq0 hqΔ hm1
  have hP0 := poisson_summable_one (mul_nonneg hlam.le hp0)
  change Summable (fun z : ℕ ↦ (P z).toReal) at hP0
  have hP1 := poisson_tsum_one (mul_nonneg hlam.le hp0)
  change ∑' z : ℕ, (P z).toReal = 1 at hP1
  have hAs : Summable (fun z : ℕ ↦ |A z| * (P z).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) (hP0.mul_left M₁)
    exact mul_le_mul_of_nonneg_right (abs_clamp_le hM₁.le (X z)) ENNReal.toReal_nonneg
  have hA2 : Summable (fun z : ℕ ↦ (A z) ^ 2 * (P z).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) (hP0.mul_left (M₁ ^ 2))
    have h1 : (A z) ^ 2 ≤ M₁ ^ 2 :=
      (sq_abs (A z)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le hM₁.le (X z)) 2)
    exact mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
  have hXs2 : Summable (fun z : ℕ ↦ (X z) ^ 2 * (P z).toReal) :=
    summable_polyDescEst_sq_poisson (fun j ↦ Ps.coeff j) m hlam hp0
  have hXs_abs : Summable (fun z : ℕ ↦ |X z| * (P z).toReal) := by
    have hdom : Summable (fun z : ℕ ↦ ((X z) ^ 2 + 1) * (P z).toReal) := by
      have heq : (fun z : ℕ ↦ ((X z) ^ 2 + 1) * (P z).toReal) =
          fun z : ℕ ↦ (X z) ^ 2 * (P z).toReal + (P z).toReal := by ext z; ring
      rw [heq]; exact hXs2.add hP0
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) hdom
    have hxt : |X z| ≤ (X z) ^ 2 + 1 := by nlinarith [sq_nonneg (|X z| - 1), sq_abs (X z)]
    exact mul_le_mul_of_nonneg_right hxt ENNReal.toReal_nonneg
  have hXs : Summable (fun z : ℕ ↦ X z * (P z).toReal) :=
    Summable.of_norm_bounded hXs_abs fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hX_mean : ∑' z : ℕ, X z * (P z).toReal = Ps.eval p := by
    have heq := tsum_polyDescEst_eq Ps m hPs.1 hlam hp0 (q₀ := 0) (scale := 1)
    simpa [X, Ps] using heq
  have hAs_noabs : Summable (fun z : ℕ ↦ A z * (P z).toReal) :=
    Summable.of_norm_bounded hAs fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hjac_err : |(|p - q₀|) - Ps.eval p| ≤ 64 * Real.sqrt (q₀ * Δ₀) / (m : ℝ) :=
    hPs.2.1 p ⟨hp0, hp4⟩
  have hsqrt_le : 64 * Real.sqrt (q₀ * Δ₀) / (m : ℝ) ≤ (1 / 125 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
    have hqΔ_le : q₀ * Δ₀ = (14400 / 10 ^ 16) * (q₀ / (k : ℝ)) * (η * Real.log (k : ℝ)) ^ 2 := by
      rw [hΔ_expr]; ring
    have hsq : Real.sqrt (q₀ * Δ₀) =
        (120 / 10 ^ 8) * (η * Real.log (k : ℝ)) * Real.sqrt (q₀ / (k : ℝ)) := by
      rw [hqΔ_le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      have h120 : Real.sqrt (14400 / 10 ^ 16 : ℝ) = 120 / 10 ^ 8 := by
        rw [show (14400 / 10 ^ 16 : ℝ) = (120 / 10 ^ 8) ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)]
      rw [h120]; ring
    have hamgm : 2 * Real.sqrt (q₀ / (k : ℝ)) ≤ q₀ + (k : ℝ)⁻¹ := by
      have h0 : Real.sqrt (q₀ / (k : ℝ)) = Real.sqrt q₀ * Real.sqrt ((k : ℝ)⁻¹) := by
        rw [div_eq_mul_inv, Real.sqrt_mul hq0]
      rw [h0]
      have hsq_id : (Real.sqrt q₀ - Real.sqrt ((k : ℝ)⁻¹)) ^ 2 =
          Real.sqrt q₀ ^ 2 + Real.sqrt ((k : ℝ)⁻¹) ^ 2 -
            2 * (Real.sqrt q₀ * Real.sqrt ((k : ℝ)⁻¹)) := by ring
      linarith [sq_nonneg (Real.sqrt q₀ - Real.sqrt ((k : ℝ)⁻¹)),
        Real.sq_sqrt hq0, Real.sq_sqrt (inv_nonneg.mpr hk_pos.le)]
    have hdiv_m : Real.log (k : ℝ) / (m : ℝ) ≤ 200 := (div_le_iff₀ hm_pos).mpr (by linarith)
    have hc : (64 * (120 / 10 ^ 8 : ℝ) * 200 / 2) ≤ 1 / 125 := by norm_num
    calc 64 * Real.sqrt (q₀ * Δ₀) / (m : ℝ)
        = (64 * (120 / 10 ^ 8 : ℝ)) * (η * (Real.log (k : ℝ) / (m : ℝ)) *
            Real.sqrt (q₀ / (k : ℝ))) := by rw [hsq]; ring
      _ ≤ (64 * (120 / 10 ^ 8 : ℝ)) * (η * 200 * ((q₀ + (k : ℝ)⁻¹) / 2)) := by
          gcongr; linarith
      _ = (64 * (120 / 10 ^ 8 : ℝ) * 200 / 2) * (η * (q₀ + (k : ℝ)⁻¹)) := by ring
      _ ≤ (1 / 125 : ℝ) * (η * (q₀ + (k : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (1 / 125 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
  have hPs_bound : |Ps.eval p| ≤ M₁ / 2 := by
    have hpq_le : |p - q₀| ≤ 4 * Δ₀ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have h64 : 64 * Real.sqrt (q₀ * Δ₀) / (m : ℝ) ≤ 64 * Δ₀ := by
      have hsq : Real.sqrt (q₀ * Δ₀) ≤ Δ₀ :=
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hqΔ hΔ_pos.le)).trans_eq
          (Real.sqrt_mul_self hΔ_pos.le)
      calc 64 * Real.sqrt (q₀ * Δ₀) / (m : ℝ)
          ≤ 64 * Δ₀ / 1 := div_le_div₀ (by positivity) (by gcongr)
            (by norm_num) (by linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1])
        _ = 64 * Δ₀ := div_one _
    have h1 : |Ps.eval p| ≤ 68 * Δ₀ := by
      have htri := abs_sub_abs_le_abs_sub (Ps.eval p) (|p - q₀|)
      rw [abs_abs] at htri
      linarith [abs_sub_comm (|p - q₀|) (Ps.eval p)]
    have hk136 : (68 : ℝ) ≤ (k : ℝ) / 2 := by linarith
    calc |Ps.eval p| ≤ 68 * Δ₀ := h1
      _ ≤ ((k : ℝ) / 2) * Δ₀ := by gcongr
      _ = M₁ / 2 := by dsimp only [M₁]; ring
  have hVarX_le := smallBin_varX_le hk hη hlam_eq hm_eq hΔ_eq hp0 hq0 hqΔ hp4
  have hX_sub_s : Summable (fun z : ℕ ↦ (X z - Ps.eval p) ^ 2 * (P z).toReal) := by
    have heq' : (fun z : ℕ ↦ (X z - Ps.eval p) ^ 2 * (P z).toReal) =
        fun z : ℕ ↦ (X z) ^ 2 * (P z).toReal - 2 * Ps.eval p * (X z * (P z).toReal) +
          (Ps.eval p) ^ 2 * (P z).toReal := by ext z; ring
    rw [heq']; exact ((hXs2.sub (hXs.mul_left _)).add (hP0.mul_left _))
  constructor
  · have hid : (∑' z : ℕ, (A z - Ps.eval p) ^ 2 * (P z).toReal) =
        (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal) + (μA - Ps.eval p) ^ 2 := by
      have heq : (fun z : ℕ ↦ (A z - Ps.eval p) ^ 2 * (P z).toReal) =
          fun z : ℕ ↦ (A z - μA) ^ 2 * (P z).toReal +
            2 * (μA - Ps.eval p) * (A z * (P z).toReal) +
            ((Ps.eval p - μA) ^ 2 - 2 * μA * (μA - Ps.eval p)) * (P z).toReal := by ext z; ring
      have hA_sub_s : Summable (fun z : ℕ ↦ (A z - μA) ^ 2 * (P z).toReal) := by
        have heq' : (fun z : ℕ ↦ (A z - μA) ^ 2 * (P z).toReal) =
            fun z : ℕ ↦ (A z) ^ 2 * (P z).toReal - 2 * μA * (A z * (P z).toReal) +
              μA ^ 2 * (P z).toReal := by ext z; ring
        rw [heq']; exact ((hA2.sub (hAs_noabs.mul_left _)).add (hP0.mul_left _))
      rw [heq, (hA_sub_s.add (hAs_noabs.mul_left _)).tsum_add (hP0.mul_left _),
        hA_sub_s.tsum_add (hAs_noabs.mul_left _), tsum_mul_left, tsum_mul_left, hP1]
      change (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal) + 2 * (μA - Ps.eval p) * μA +
        ((Ps.eval p - μA) ^ 2 - 2 * μA * (μA - Ps.eval p)) * 1 = _
      ring
    have hclamp_le : (∑' z : ℕ, (A z - Ps.eval p) ^ 2 * (P z).toReal) ≤
        ∑' z : ℕ, (X z - Ps.eval p) ^ 2 * (P z).toReal := by
      have hA_sub_s : Summable (fun z : ℕ ↦ (A z - Ps.eval p) ^ 2 * (P z).toReal) := by
        have heq' : (fun z : ℕ ↦ (A z - Ps.eval p) ^ 2 * (P z).toReal) =
            fun z : ℕ ↦ (A z) ^ 2 * (P z).toReal - 2 * Ps.eval p * (A z * (P z).toReal) +
              (Ps.eval p) ^ 2 * (P z).toReal := by ext z; ring
        rw [heq']; exact ((hA2.sub (hAs_noabs.mul_left _)).add (hP0.mul_left _))
      refine hA_sub_s.tsum_le_tsum (fun z ↦ ?_) hX_sub_s
      refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      have hc := abs_clamp_sub_target_le (M := M₁) (hPs_bound.trans (by linarith)) (x := X z)
      have hsq := sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2
      linarith [sq_abs (clamp M₁ (X z) - Ps.eval p), sq_abs (X z - Ps.eval p)]
    calc (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal)
        ≤ (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal) + (μA - Ps.eval p) ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
      _ = ∑' z : ℕ, (A z - Ps.eval p) ^ 2 * (P z).toReal := hid.symm
      _ ≤ ∑' z : ℕ, (X z - Ps.eval p) ^ 2 * (P z).toReal := hclamp_le
      _ ≤ 10 ^ (-22 : ℤ) * η ^ 4 * (k : ℝ)⁻¹ := hVarX_le.1
  · have hμA_clamp : |μA - Ps.eval p| ≤ (1 / 2000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by
      have hcb := clamp_bias_le_of_mean (fun _ ↦ ENNReal.toReal_nonneg) hM₁ hPs_bound
        hXs hX_mean hAs_noabs hX_sub_s
      have hsg := small_growth_deg7_le hk
      have hc34 : (2 : ℝ) * 10 ^ (-14 : ℤ) * 10 ^ (-20 : ℤ) ≤ 1 / 2000 := by norm_num
      calc |μA - Ps.eval p| ≤ 2 * (∑' z : ℕ, (X z - Ps.eval p) ^ 2 * (P z).toReal) / M₁ := hcb
        _ ≤ 2 * (10 ^ (-14 : ℤ) * ((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 3 *
              (Real.log (k : ℝ)) ^ 4 * (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) *
              (k : ℝ)⁻¹ * (M₁ * η ^ 2 / (k : ℝ))) / M₁ := by gcongr; exact hVarX_le.2
        _ = 2 * 10 ^ (-14 : ℤ) * (((Nat.floor (Real.log (k : ℝ) / 100) : ℝ) + 1) ^ 3 *
              (Real.log (k : ℝ)) ^ 4 * (576 : ℝ) ^ Nat.floor (Real.log (k : ℝ) / 100) / (k : ℝ)) *
              η ^ 2 * (k : ℝ)⁻¹ := by
              have := hM₁.ne'; field_simp
        _ ≤ 2 * 10 ^ (-14 : ℤ) * ((10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) / (k : ℝ)) *
              η ^ 2 * (k : ℝ)⁻¹ := by gcongr
        _ = (2 * 10 ^ (-14 : ℤ) * 10 ^ (-20 : ℤ) : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by
              rw [mul_div_cancel_right₀ _ hk_pos.ne']; ring
        _ ≤ (1 / 2000 : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by gcongr
        _ = (1 / 2000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
    have htri : abs (μA - |p - q₀|) ≤ |μA - Ps.eval p| + |(|p - q₀|) - Ps.eval p| := by
      rw [abs_sub_comm (|p - q₀|) (Ps.eval p)]; exact abs_sub_le _ _ _
    have h1 : (1 / 2000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ ≤ (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
      have hη_sq : η ^ 2 ≤ 2 * η := by
        calc η ^ 2 = η * η := sq η
          _ ≤ 2 * η := mul_le_mul_of_nonneg_right hη2 hη.le
      have hqpos : (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ := by linarith
      calc (1 / 2000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹
          ≤ (1 / 2000 : ℝ) * (2 * η) * (q₀ + (k : ℝ)⁻¹) := by gcongr
        _ = (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
    calc abs (μA - |p - q₀|) ≤ |μA - Ps.eval p| + |(|p - q₀|) - Ps.eval p| := htri
      _ ≤ (1 / 2000 : ℝ) * η ^ 2 * (k : ℝ)⁻¹ + 64 * Real.sqrt (q₀ * Δ₀) / (m : ℝ) := by gcongr
      _ ≤ (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) + (1 / 125 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
          gcongr
      _ = (9 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring

theorem smallBinEst_moments {k m : ℕ} (hk : 2 ^ 150 ≤ k) {η lam Δ₀ p q₀ : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2)
    (hlam_eq : lam = (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ)))
    (hm_eq : m = Nat.floor (Real.log (k : ℝ) / 100))
    (hΔ_eq : Δ₀ = (14400 : ℝ) * Real.log (k : ℝ) / lam)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q₀) (hqΔ : q₀ ≤ Δ₀) :
    let P := poissonPMF (lam * p) (mul_nonneg (by
      have h103 := log_ge_103_of_ge_pow150 hk
      have _ : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
      rw [hlam_eq]; positivity) hp0)
    let μ := ∑' y : ℕ, ∑' z : ℕ, smallBinEst k m lam Δ₀ q₀ y z * (P y).toReal * (P z).toReal
    abs (μ - |p - q₀|) ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) ∧
    (∑' y : ℕ, ∑' z : ℕ,
      (smallBinEst k m lam Δ₀ q₀ y z - μ) ^ 2 * (P y).toReal * (P z).toReal) ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  classical
  have h103 := log_ge_103_of_ge_pow150 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
  have hk_ge45 : (10 : ℝ) ^ 45 ≤ (k : ℝ) := k_ge_pow10_45 hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ_eq]; positivity
  have hk_inv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_ge1
  have hlog4 := log_pow_four_le_k hk
  have hlog_le_k : Real.log (k : ℝ) ≤ (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
  have hlog2_le_k : (Real.log (k : ℝ)) ^ 2 ≤ (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 4)).trans hlog4
  have hk40_le : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹ :=
    inv_anti₀ hk_pos (le_self_pow₀ hk_ge1 (by norm_num))
  have hk40_le2 : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹ ^ 2 := by
    calc ((k : ℝ) ^ 40)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ hk_ge1 (by norm_num : 2 ≤ 40))
      _ = (k : ℝ)⁻¹ ^ 2 := (inv_pow _ _).symm
  have hk39_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹ := by
    rw [show ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) = ((k : ℝ) ^ 38)⁻¹ * (k : ℝ)⁻¹ by
      have := hk_pos.ne'; field_simp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show (10 : ℝ) ^ (-40 : ℤ) = ((10 : ℝ) ^ 40)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) ((by norm_num : (10 : ℝ) ^ 40 ≤ 10 ^ 45).trans
      (hk_ge45.trans (le_self_pow₀ hk_ge1 (by norm_num))))
  have hk38_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 2 ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹ := by
    rw [show ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 2 = ((k : ℝ) ^ 37)⁻¹ * (k : ℝ)⁻¹ by
      have := hk_pos.ne'; field_simp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show (10 : ℝ) ^ (-40 : ℤ) = ((10 : ℝ) ^ 40)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) ((by norm_num : (10 : ℝ) ^ 40 ≤ 10 ^ 45).trans
      (hk_ge45.trans (le_self_pow₀ hk_ge1 (by norm_num))))
  have hΔ_expr : Δ₀ = 14400 * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (10 ^ 16 * (k : ℝ)) := by
    rw [hΔ_eq, hlam_eq]
    have hk_ne := hk_pos.ne'; have hlog_ne : Real.log (k : ℝ) ≠ 0 := by linarith
    have hη_ne := hη.ne'; field_simp
  have hinv_lam : lam⁻¹ = η ^ 2 * Real.log (k : ℝ) / (10 ^ 16 * (k : ℝ)) := by
    rw [hlam_eq]
    have hk_ne := hk_pos.ne'; have hlog_ne : Real.log (k : ℝ) ≠ 0 := by linarith
    have hη_ne := hη.ne'; field_simp
  have hinv_lam_le : lam⁻¹ ≤ 10 ^ (-16 : ℤ) * η ^ 2 := by
    calc lam⁻¹ = 10 ^ (-16 : ℤ) * η ^ 2 * (Real.log (k : ℝ) / (k : ℝ)) := by
          rw [hinv_lam]; norm_num; ring
      _ ≤ 10 ^ (-16 : ℤ) * η ^ 2 * 1 := by gcongr; exact (div_le_one hk_pos).mpr hlog_le_k
      _ = 10 ^ (-16 : ℤ) * η ^ 2 := mul_one _
  have hΔ_le : Δ₀ ≤ 10 ^ (-30 : ℤ) * η ^ 2 := by
    calc Δ₀ = (14400 / 10 ^ 16) * η ^ 2 * ((Real.log (k : ℝ)) ^ 2 / (k : ℝ)) := by
          rw [hΔ_expr]; ring
      _ ≤ (14400 / 10 ^ 16) * η ^ 2 * (10 ^ (-20 : ℤ)) := by
          gcongr; exact (div_le_iff₀ hk_pos).mpr (by linarith [hlog2_le_k])
      _ ≤ 10 ^ (-30 : ℤ) * η ^ 2 := by
          have : (0 : ℝ) ≤ η ^ 2 := by positivity
          nlinarith [show (14400 / 10 ^ 16 : ℝ) * 10 ^ (-20 : ℤ) ≤ 10 ^ (-30 : ℤ) by norm_num]
  have hM₁_le : (k : ℝ) * Δ₀ ≤ 10 ^ (-30 : ℤ) * η ^ 2 * (k : ℝ) := by
    calc (k : ℝ) * Δ₀ ≤ (k : ℝ) * (10 ^ (-30 : ℤ) * η ^ 2) := by gcongr
      _ = 10 ^ (-30 : ℤ) * η ^ 2 * (k : ℝ) := by ring
  let P := poissonPMF (lam * p) (mul_nonneg hlam.le hp0)
  let S : Set ℕ := {y : ℕ | (y : ℝ) ≤ 3 * lam * Δ₀}
  let Ps := smallBinPoly m Δ₀ q₀
  let M₁ := (k : ℝ) * Δ₀
  have hM₁ : 0 < M₁ := by positivity
  let X : ℕ → ℝ := fun z ↦ ∑ j ∈ Finset.range (m + 1), Ps.coeff j * shiftedDescEst lam 0 j z
  let A : ℕ → ℝ := fun z ↦ clamp M₁ (X z)
  let B : ℕ → ℝ := fun z ↦ |(z : ℝ) / lam - q₀|
  have hP0 := poisson_summable_one (mul_nonneg hlam.le hp0)
  change Summable (fun z : ℕ ↦ (P z).toReal) at hP0
  have hP1 := poisson_tsum_one (mul_nonneg hlam.le hp0)
  change ∑' z : ℕ, (P z).toReal = 1 at hP1
  have hem := emp_poisson_moments hlam hp0 (q₀ := q₀)
  have hAs : Summable (fun z : ℕ ↦ |A z| * (P z).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) (hP0.mul_left M₁)
    exact mul_le_mul_of_nonneg_right (abs_clamp_le hM₁.le (X z)) ENNReal.toReal_nonneg
  have hA2 : Summable (fun z : ℕ ↦ (A z) ^ 2 * (P z).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) (hP0.mul_left (M₁ ^ 2))
    have h1 : (A z) ^ 2 ≤ M₁ ^ 2 :=
      (sq_abs (A z)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le hM₁.le (X z)) 2)
    exact mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
  have hAs_noabs : Summable (fun z : ℕ ↦ A z * (P z).toReal) :=
    Summable.of_norm_bounded hAs fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hBs : Summable (fun z : ℕ ↦ |B z| * (P z).toReal) := by
    simpa [B, abs_abs] using hem.2.1
  have hB2_noabs : Summable (fun z : ℕ ↦ (B z) ^ 2 * (P z).toReal) := by
    simpa [B] using hem.2.2.1
  have hsplit := bin_cond_split (mul_nonneg hlam.le hp0) S A B hAs hBs hA2 hB2_noabs
  have hf_eq : ∀ y z : ℕ, smallBinEst k m lam Δ₀ q₀ y z = if y ∈ S then A z else B z := by
    intro y z; rw [smallBinEst_def]; simp only [S, Set.mem_ofPred_eq, A, B, X, Ps, M₁]
  set α := (P.toOuterMeasure S).toReal
  set μA := ∑' z : ℕ, A z * (P z).toReal
  set μB := ∑' z : ℕ, B z * (P z).toReal
  set μ := α * μA + (1 - α) * μB
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hα1 : α ≤ 1 := prob_le_one
  have hμA_abs : |μA| ≤ M₁ := by
    have hnorm := norm_tsum_le_tsum_norm (hAs.congr fun z ↦ by
      rw [← abs_of_nonneg ENNReal.toReal_nonneg, ← abs_mul, ← Real.norm_eq_abs])
    calc |μA| ≤ ∑' z : ℕ, |A z| * (P z).toReal := by
          simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hnorm
      _ ≤ ∑' z : ℕ, M₁ * (P z).toReal :=
          hAs.tsum_le_tsum (fun z ↦ mul_le_mul_of_nonneg_right (abs_clamp_le hM₁.le (X z))
            ENNReal.toReal_nonneg) (hP0.mul_left M₁)
      _ = M₁ := by rw [tsum_mul_left, hP1, mul_one]
  have hμ_eq : (∑' y : ℕ, ∑' z : ℕ,
      smallBinEst k m lam Δ₀ q₀ y z * (P y).toReal * (P z).toReal) = μ := by
    simp_rw [hf_eq]; exact hsplit.1
  have hvar_eq : (∑' y : ℕ, ∑' z : ℕ,
      (smallBinEst k m lam Δ₀ q₀ y z - μ) ^ 2 * (P y).toReal * (P z).toReal) =
      α * (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal) +
        (1 - α) * (∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal) +
        α * (1 - α) * (μA - μB) ^ 2 := by
    simp_rw [hf_eq]; exact hsplit.2
  dsimp only
  rw [hμ_eq, hvar_eq]
  have hVarA_uncond : (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal) ≤ 4 * M₁ ^ 2 := by
    have hA_sub_s : Summable (fun z : ℕ ↦ (A z - μA) ^ 2 * (P z).toReal) := by
      have heq' : (fun z : ℕ ↦ (A z - μA) ^ 2 * (P z).toReal) =
          fun z : ℕ ↦ (A z) ^ 2 * (P z).toReal - 2 * μA * (A z * (P z).toReal) +
            μA ^ 2 * (P z).toReal := by ext z; ring
      rw [heq']; exact ((hA2.sub (hAs_noabs.mul_left _)).add (hP0.mul_left _))
    calc (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal)
        ≤ ∑' z : ℕ, (4 * M₁ ^ 2) * (P z).toReal := by
          refine hA_sub_s.tsum_le_tsum (fun z ↦ ?_) (hP0.mul_left _)
          refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          have h1 : |A z - μA| ≤ 2 * M₁ :=
            (abs_sub _ _).trans (by linarith [abs_clamp_le hM₁.le (X z), hμA_abs])
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          linarith [sq_abs (A z - μA), show (2 * M₁) ^ 2 = 4 * M₁ ^ 2 by ring]
      _ = 4 * M₁ ^ 2 := by rw [tsum_mul_left, hP1, mul_one]
  have hVarB_le : (∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal) ≤ p / lam :=
    smallBin_emp_varB_le hlam hp0
  have hVarB_nn : 0 ≤ ∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal :=
    tsum_nonneg fun z ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hVarA_nn : 0 ≤ ∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal :=
    tsum_nonneg fun z ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hμB_uncond : abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (p / lam) := by
    rw [← one_mul (p / lam)]
    refine emp_sign_flip_bias_le hlam hp0 (q₀ := q₀) (tailProb := 1) ?_
    split_ifs <;> exact prob_le_one
  have hp_lam_le : p / lam ≤ 10 ^ (-16 : ℤ) * η ^ 2 * p := by
    calc p / lam = p * lam⁻¹ := div_eq_mul_inv p lam
      _ ≤ p * (10 ^ (-16 : ℤ) * η ^ 2) := by gcongr
      _ = 10 ^ (-16 : ℤ) * η ^ 2 * p := by ring
  by_cases hp4 : p ≤ 4 * Δ₀
  · have hsb := smallBin_small_branch_bounds hk hη hη2 hlam_eq hm_eq hΔ_eq hp0 hq0 hqΔ hp4
    exact smallBin_branch_le4 hη hη2 hlam hlam_eq hΔ_expr hp0 hq0 hqΔ hp4 hk_pos hk_inv h103
      hlog4 hlog2_le_k hk40_le hk40_le2 hα0 hα1 hsb.1 hVarA_nn hVarB_le hVarB_nn
      hsb.2 hμB_uncond
      (fun hp2 ↦ by
        have h1α : 1 - α = (P.toOuterMeasure {Y : ℕ | 3 * lam * Δ₀ < (Y : ℝ)}).toReal :=
          poisson_one_sub_event_prob (mul_nonneg hlam.le hp0) S _
            (fun y ↦ by simp only [Set.mem_ofPred_eq, S, not_le])
        rw [h1α]
        exact small_S_compl_prob_le hk hlam hp0 hΔ_eq hp2)
      (fun hp2 ↦ by
        have hflip := small_emp_flip_prob_le hk hlam hp0 hqΔ hΔ_eq hp2
        exact emp_sign_flip_bias_le hlam hp0 (q₀ := q₀) (tailProb := ((k : ℝ) ^ 40)⁻¹) (by
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith))]; exact hflip))
  · push Not at hp4
    have hmem := small_S_mem_prob_le hk hlam hp0 hΔ_eq hp4
    have hα_exp : α ≤ ((k : ℝ) ^ 40)⁻¹ * Real.exp (-(3 / 256) * lam * p) := by
      simpa [α, S] using hmem
    have hflip := small_emp_flip_prob_le hk hlam hp0 hqΔ hΔ_eq (by linarith)
    have hμB_tight : abs (μB - |p - q₀|) ≤ 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ := by
      have hbi := emp_sign_flip_bias_le hlam hp0 (q₀ := q₀) (tailProb := ((k : ℝ) ^ 40)⁻¹) (by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith))]; exact hflip)
      have hsq_le : ((k : ℝ) ^ 40)⁻¹ * (p / lam) ≤
          (10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹) ^ 2 := by
        calc ((k : ℝ) ^ 40)⁻¹ * (p / lam)
            ≤ (k : ℝ)⁻¹ ^ 2 * (10 ^ (-16 : ℤ) * η ^ 2 * p) := by gcongr
          _ ≤ (k : ℝ)⁻¹ ^ 2 * (10 ^ (-16 : ℤ) * η ^ 2 * 1) := by gcongr
          _ = (10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹) ^ 2 := by norm_num; ring
      calc abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (((k : ℝ) ^ 40)⁻¹ * (p / lam)) := hbi
        _ ≤ 2 * Real.sqrt ((10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹) ^ 2) := by gcongr
        _ = 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ := by rw [Real.sqrt_sq (by positivity)]; ring
    exact smallBin_branch_gt4 hη hη2 hlam hp0 hq0 hqΔ hp4 hk_pos hk_inv hk40_le hk39_le hk38_le
      hinv_lam_le hM₁ hM₁_le hα0 hα1 hμA_abs hVarA_uncond hVarB_le hVarB_nn hp_lam_le
      hα_exp hμB_tight

end SmallBinMomentTheorem

end

end Papers.arxiv_2508_03826
