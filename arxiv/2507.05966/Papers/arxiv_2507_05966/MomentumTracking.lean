module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_05966.StochasticTrajectories

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Papers.arxiv_2507_05966.DeterministicLemmas

/-!
# Momentum Tracking Error Decomposition and Average Bound (`arXiv:2507.05966v1`)

Exact pathwise decomposition of `m_t(ω) - ∇F(x_t(ω))` into initial-gradient decay, weighted
martingale-difference noise, and weighted gradient drift, together with the combined average $L^1$
momentum tracking error bound (`arXiv:2507.05966v1`, Appendix B.3, Eqs. (45)–(50)).

## Main declarations

- `Papers.arxiv_2507_05966.adamFirstMoment_sub_gradient_eq`
- `Papers.arxiv_2507_05966.momentum_error_avg_le`
- `Papers.arxiv_2507_05966.momentum_error_avg_le_of_expected`
- `Papers.arxiv_2507_05966.momentum_error_avg_le_of_boundedVariance`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`,
Appendix B.3):
- **Lines 892–910, Eq. (45)**: `adamFirstMoment_sub_gradient_eq`.
- **Lines 912–975, Eqs. (46)–(50)**: `momentum_error_avg_le` (conditional Assumption C.3 and
  literal pathwise Condition 1), `momentum_error_avg_le_of_expected` (unconditional variance and
  expected Condition 1).

## Formalization Notes

1. **Conditional vs. unconditional variance and pathwise Condition 1 (Eqs. (48), (50))**:
   Under conditional Assumption C.3 (`HasConditionalPAffineVariance`) and literal pathwise
   Condition 1 (`HasPathwiseGradNormRatioBound`, Section 2.3 line 342), Eq. (50) holds directly
   (`momentum_error_avg_le`) via a weighted self-normalized martingale $L^1$ bound, bypassing
   the invalid implication in Appendix B.3 Eq. (48) step `(x)` (lines 943–944). Under the
   strictly weaker unconditional variance `HasPAffineVariance`, Eq. (50) holds with expected
   Condition 1 (`HasExpectedGradNormRatioBound`, `momentum_error_avg_le_of_expected`).
2. **Effective noise factor $\sigma_1$**:
   Eq. (17) (line 564), Eq. (50) (line 970), and Eq. (51) (line 981) retain `σ₁` in
   `σ₀ + √((2 - p) / 2) * σ₁` (`effectiveNoise σ₀ σ₁ p`), which is omitted in Theorem 3.1
   (line 441), Corollary 3.3 (line 475), and Section 4 Proof Sketch (line 580)
   (`README.md#formalization-notes` §3).

## Implementation notes

- **Zero-based indexing**: Algorithm 1 runs `t = 0, ..., T - 1` with `m_{-1} = 0`, and smoothness
  on `[x_k, x_{k+1}]` uses `‖∇F(x_k)‖^q` directly for `0 ≤ k < t < T`.
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

/-! ### Momentum tracking error decomposition and average $L^1$ bound -/

section MomentumTracking

private lemma rpow_le_one_sub_add_mul {a q : ℝ} (ha : 0 ≤ a) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    a ^ q ≤ (1 - q) + q * a := by
  simpa only [Real.one_rpow, one_mul, mul_one] using
    Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hq1) hq0 zero_le_one ha
      (sub_add_cancel 1 q)

private lemma rpow_le_two_sub_div_two_add {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    a ^ p ≤ (2 - p) / 2 + (p / 2) * a ^ 2 := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (by linarith : 0 ≤ (2 - p) / 2) (by linarith : 0 ≤ p / 2) zero_le_one (sq_nonneg a) (by ring)
  have hlhs : (1 : ℝ) ^ ((2 - p) / 2) * (a ^ 2) ^ (p / 2) = a ^ p := by
    rw [Real.one_rpow, one_mul, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha]; congr 1; ring
  rw [hlhs, mul_one] at h; exact h

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_left (by positivity) |>.mpr
    (by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b])

private lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (f : Ω → ℝ) (hf : MemLp f 2 ℙ) :
    ∫ ω, f ω ∂ℙ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂ℙ) := by
  refine Real.le_sqrt_of_sq_le ?_
  set m : ℝ := ∫ ω, f ω ∂ℙ
  have hf1 : Integrable f ℙ := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) ℙ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (by norm_num)
  have hnonneg : 0 ≤ ∫ ω, (f ω ^ 2 - 2 * m * f ω) + m ^ 2 ∂ℙ := integral_nonneg fun ω ↦ by
    rw [show (f ω ^ 2 - 2 * m * f ω) + m ^ 2 = (f ω - m) ^ 2 by ring]; exact sq_nonneg _
  rw [integral_add (f := fun ω ↦ f ω ^ 2 - 2 * m * f ω) (g := fun _ ↦ m ^ 2)
      (hf2.sub (hf1.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * m * f ω) hf2 (hf1.const_mul (2 * m)),
    integral_const_mul (2 * m) f, integral_const (m ^ 2), probReal_univ, one_smul] at hnonneg
  linarith

private lemma sum_pow_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne n, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    field_simp [sub_ne_zero.mpr hr1.ne]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (sub_pos.mpr hr1).le

private lemma sum_pow_sub_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (n - 1 - k) ≤ 1 / (1 - r) := by
  rw [Finset.sum_range_reflect (fun k ↦ r ^ k) n]; exact sum_pow_range_le hr0 hr1 n

private lemma sum_range_sum_Iic_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * a k ≤
      (1 / (1 - r)) * ∑ k ∈ Finset.range T, a k := by
  have hrew : ∀ t ∈ Finset.range T, (∑ k ∈ Finset.range (t + 1), r ^ (t - k) * a k) =
      ∑ k ∈ Finset.range T, if k ≤ t then r ^ (t - k) * a k else 0 := fun t ht ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := Finset.mem_range.mp ht; omega
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← Finset.sum_filter, show (Finset.range T).filter (k ≤ ·) = Finset.Ico k T from by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range,
    show (∑ m ∈ Finset.range (T - k), r ^ (k + m - k) * a k) =
      a k * ∑ m ∈ Finset.range (T - k), r ^ m from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_sub_cancel_left]; ring,
    mul_comm (1 / (1 - r))]
  exact mul_le_mul_of_nonneg_left (sum_pow_range_le hr0 hr1 (T - k)) (ha k)

private lemma sum_range_sum_lt_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, r ^ (t - k) * a k ≤
      (r / (1 - r)) * ∑ k ∈ Finset.range T, a k := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero,
    show ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (m + 1), r ^ (m + 1 - k) * a k =
      r * ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (m + 1), r ^ (m - k) * a k from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← mul_assoc, ← pow_succ', show m - k + 1 = m + 1 - k by omega]]
  have hsub : ∑ k ∈ Finset.range M, a k ≤ ∑ k ∈ Finset.range (M + 1), a k := by
    rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (ha M)
  exact (mul_le_mul_of_nonneg_left ((sum_range_sum_Iic_mul_le hr0 hr1 ha M).trans
    (mul_le_mul_of_nonneg_left hsub (by positivity))) hr0).trans_eq (by ring)

private lemma sum_sqrt_range_le {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) {T : ℕ} (hT : 0 < T) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, Real.sqrt (f t) ≤
      Real.sqrt (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, f t) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
    (fun _ ↦ (1 : ℝ)) (fun t ↦ Real.sqrt (f t))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  rw [Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (hf t)] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, one_div, inv_pow]
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hTpos.ne'])

/-- Integrability of `adamFirstMoment` when each stochastic gradient `g k` is integrable. -/
theorem integrable_adamFirstMoment {d : ℕ} {Ω : Type*} [MeasureSpace Ω] (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hg : ∀ k : ℕ, Integrable (g k) ℙ) (t : ℕ) :
    Integrable (fun ω ↦ adamFirstMoment cfg x₀ g t ω) ℙ := by
  rw [show (fun ω ↦ adamFirstMoment cfg x₀ g t ω) =
      fun ω ↦ (1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1), (cfg.beta1 ^ (t - k)) • g k ω from
    funext (adamFirstMoment_eq_sum cfg x₀ g t)]
  exact (integrable_finsetSum (Finset.range (t + 1)) fun k _ ↦
    (hg k).smul (cfg.beta1 ^ (t - k))).smul (1 - cfg.beta1)

/-- Exact pathwise momentum error decomposition (Eq. (45) of Peng et al., lines 904–908):
`m_t(ω) - ∇F(x_t(ω))` decomposes into initial-gradient decay `-(β₁ ^ (t + 1)) • ∇F(x₀)`,
exponentially weighted stochastic gradient noise
`(1 - β₁) ∑_{k=0}^t β₁^{t-k} (g_k(ω) - ∇F(x_k(ω)))`, and exponentially weighted gradient
drift `- ∑_{k=0}^{t-1} β₁^{t-k} (∇F(x_{k+1}(ω)) - ∇F(x_k(ω)))`. -/
theorem adamFirstMoment_sub_gradient_eq {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℕ) (ω : Ω) :
    adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω) =
      -(cfg.beta1 ^ (t + 1)) • gradient F x₀ +
        (1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
          (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω)) -
        ∑ k ∈ Finset.range t,
          (cfg.beta1 ^ (t - k)) •
            (gradient F (adamIterate cfg x₀ g (k + 1) ω) -
              gradient F (adamIterate cfg x₀ g k ω)) := by
  induction t with
  | zero =>
    simp only [adamFirstMoment_zero, adamIterate_zero, zero_add, pow_one, Finset.range_one,
      Finset.sum_singleton, Nat.sub_self, pow_zero, one_smul, Finset.range_zero,
      Finset.sum_empty, sub_zero]
    module
  | succ t ih =>
    have hsplit : adamFirstMoment cfg x₀ g (t + 1) ω -
          gradient F (adamIterate cfg x₀ g (t + 1) ω) =
        cfg.beta1 • (adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)) +
          (1 - cfg.beta1) • (g (t + 1) ω - gradient F (adamIterate cfg x₀ g (t + 1) ω)) -
          cfg.beta1 • (gradient F (adamIterate cfg x₀ g (t + 1) ω) -
            gradient F (adamIterate cfg x₀ g t ω)) := by
      rw [adamFirstMoment_succ cfg x₀ g t ω]; module
    rw [hsplit, ih]
    have h1 : cfg.beta1 • (-cfg.beta1 ^ (t + 1) • gradient F x₀) =
        -cfg.beta1 ^ (t + 1 + 1) • gradient F x₀ := by rw [smul_smul, mul_neg, ← pow_succ']
    have h2 : cfg.beta1 • ((1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
          (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))) +
          (1 - cfg.beta1) • (g (t + 1) ω - gradient F (adamIterate cfg x₀ g (t + 1) ω)) =
        (1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1 + 1),
          (cfg.beta1 ^ (t + 1 - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω)) := by
      rw [smul_comm cfg.beta1 (1 - cfg.beta1), Finset.smul_sum, ← smul_add,
        Finset.sum_range_succ (fun k ↦ (cfg.beta1 ^ (t + 1 - k)) •
          (g k ω - gradient F (adamIterate cfg x₀ g k ω))) (t + 1),
        Nat.sub_self, pow_zero, one_smul]
      congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [smul_smul, ← pow_succ', show t - k + 1 = t + 1 - k by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega]
    have h3 : cfg.beta1 • ∑ k ∈ Finset.range t, (cfg.beta1 ^ (t - k)) •
          (gradient F (adamIterate cfg x₀ g (k + 1) ω) - gradient F (adamIterate cfg x₀ g k ω)) +
          cfg.beta1 • (gradient F (adamIterate cfg x₀ g (t + 1) ω) -
            gradient F (adamIterate cfg x₀ g t ω)) =
        ∑ k ∈ Finset.range (t + 1), (cfg.beta1 ^ (t + 1 - k)) •
          (gradient F (adamIterate cfg x₀ g (k + 1) ω) -
            gradient F (adamIterate cfg x₀ g k ω)) := by
      rw [Finset.smul_sum, Finset.sum_range_succ (fun k ↦ (cfg.beta1 ^ (t + 1 - k)) •
          (gradient F (adamIterate cfg x₀ g (k + 1) ω) - gradient F (adamIterate cfg x₀ g k ω))) t,
        show t + 1 - t = 1 by omega, pow_one]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [smul_smul, ← pow_succ', show t - k + 1 = t + 1 - k by
        have := (Finset.mem_range.mp hk).le; omega]
    rw [← h1, ← h2, ← h3]; module

private lemma isMartingaleDifference_gradNoise {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1)
    (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2)
    (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ) :
    IsMartingaleDifference (fun k ω ↦ g k ω - gradient F (adamIterate cfg x₀ g k ω)) ℱ ℙ ∧
      ∀ k : ℕ, MemLp (fun ω ↦ g k ω - gradient F (adamIterate cfg x₀ g k ω)) 2 ℙ := by
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦
    ((hsg.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable.aemeasurable
  have hgrad_L2 : ∀ k : ℕ, MemLp (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) 2 ℙ := fun k ↦
    hF.memLp_gradient_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae k 2
  have hd_L2 : ∀ k : ℕ,
      MemLp (fun ω ↦ g k ω - gradient F (adamIterate cfg x₀ g k ω)) 2 ℙ := fun k ↦
    (hsg.memLp k).sub (hgrad_L2 k)
  refine ⟨?_, hd_L2⟩
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ (hd_L2 k).integrable one_le_two, fun k ↦ ?_⟩
  · exact (hsg.stronglyMeasurable_succ k).sub
      ((hF.continuous_gradient.comp_stronglyMeasurable (hsg.stronglyAdapted k)).mono
        (ℱ.mono (Nat.le_succ k)))
  · have hg_int : Integrable (g k) ℙ := (hsg.memLp k).integrable one_le_two
    have hgrad_int : Integrable (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) ℙ :=
      (hgrad_L2 k).integrable one_le_two
    have hsub : ℙ[fun ω ↦ g k ω - gradient F (adamIterate cfg x₀ g k ω) | ℱ k] =ᵐ[ℙ]
        ℙ[g k | ℱ k] - ℙ[fun ω ↦ gradient F (adamIterate cfg x₀ g k ω) | ℱ k] :=
      condExp_sub hg_int hgrad_int (ℱ k)
    have hcond_grad := condExp_of_stronglyMeasurable (ℱ.le k)
      (hF.continuous_gradient.comp_stronglyMeasurable (hsg.stronglyAdapted k)) hgrad_int
    filter_upwards [hsub, hsg.condExp_ae_eq k] with ω hsub_ω hg_ω
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub_ω hg_ω ⊢
    rw [hsub_ω, hg_ω, hcond_grad, sub_self]

private lemma momentum_init_avg_le {d : ℕ} (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hβ₁ : 0 ≤ cfg.beta1) (hβ₁_lt : cfg.beta1 < 1)
    {T : ℕ} (hT : 0 < T) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖ ≤
      ‖gradient F x₀‖ / (T * (1 - cfg.beta1)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1β₁ : 0 < 1 - cfg.beta1 := sub_pos.mpr hβ₁_lt
  have hsum : ∑ t ∈ Finset.range T, cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖ ≤
      (1 / (1 - cfg.beta1)) * ‖gradient F x₀‖ :=
    (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
      (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hβ₁ t) hβ₁_lt.le)
      (norm_nonneg _)).trans
      ((Finset.sum_mul _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_right (sum_pow_range_le hβ₁ hβ₁_lt T) (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by field_simp [hTpos.ne', h1β₁.ne'])

private lemma beta1_lt_and_sq_bounds {cfg : AdamParams} (hβ₁ : 0 ≤ cfg.beta1)
    (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2) :
    cfg.beta1 < 1 ∧ 0 < 1 - cfg.beta1 ∧ 0 ≤ cfg.beta1 ^ 2 ∧
      cfg.beta1 ^ 2 < 1 ∧ 0 < 1 - cfg.beta1 ^ 2 :=
  ⟨by nlinarith, sub_pos.mpr (by nlinarith), sq_nonneg cfg.beta1, by nlinarith,
    sub_pos.mpr (by nlinarith)⟩

private lemma momentum_noise_step_le {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g) (t : ℕ) :
    ∫ ω, ‖(1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
      (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ ≤
      Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
        (1 - cfg.beta1) * Real.sqrt (∑ k ∈ Finset.range (t + 1),
          cfg.beta1 ^ (2 * (t - k)) * (p * σ₁ ^ 2 / 2) *
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2 ∂ℙ) := by
  obtain ⟨hβ₁_lt, h1β₁, hβ₁sq0, hβ₁sq1, h1β₁sq⟩ := beta1_lt_and_sq_bounds hβ₁ hβ₂1 hβ
  obtain ⟨hdNoise, hdNoise_L2⟩ := isMartingaleDifference_gradNoise hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦
    ((hsg.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable.aemeasurable
  have hgrad_L2 : ∀ k : ℕ, MemLp (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) 2 ℙ := fun k ↦
    hF.memLp_gradient_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae k 2
  set dNoise : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ g k ω - gradient F (adamIterate cfg x₀ g k ω)
  set G₂ : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2 ∂ℙ
  have hrpow_int : ∀ k, ∫ ω, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ p ∂ℙ ≤
      (2 - p) / 2 + (p / 2) * G₂ k := fun k ↦ by
    have hint_sq := (hgrad_L2 k).integrable_norm_pow (by norm_num)
    have hint_rhs : Integrable (fun ω ↦
        (2 - p) / 2 + (p / 2) * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2) ℙ :=
      (integrable_const ((2 - p) / 2)).add (hint_sq.const_mul (p / 2))
    obtain ⟨C, hC⟩ := norm_bound_on_adamBall cfg x₀ g k hlr hβ₁ hβ₂0 hβ₂1 hβ hε
      (gradient F) hF.continuous_gradient
    have hint_lhs : Integrable (fun ω ↦ ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ p) ℙ :=
      Integrable.of_bound
        ((Real.continuous_rpow_const hpaff.exponent_nonneg).comp_aestronglyMeasurable
          (hgrad_L2 k).norm.aestronglyMeasurable) ((max C 0) ^ p) (ae_of_all ℙ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) ((hC ω).trans (le_max_left _ _))
            hpaff.exponent_nonneg)
    have hmono := integral_mono hint_lhs hint_rhs fun ω ↦
      rpow_le_two_sub_div_two_add (norm_nonneg _) hpaff.exponent_nonneg hpaff.exponent_le_two
    rwa [integral_add (integrable_const _) (hint_sq.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hmono
  set U₁ : ℝ := ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) * σ₀ ^ 2
  set U₂ : ℝ := ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) * ((2 - p) / 2 * σ₁ ^ 2)
  set U₃ : ℝ := ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) * (p * σ₁ ^ 2 / 2) * G₂ k
  have h2p_nn : 0 ≤ (2 - p) / 2 := div_nonneg (sub_nonneg.mpr hpaff.exponent_le_two) zero_le_two
  have hU₁_nn : 0 ≤ U₁ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hβ₁ _) (sq_nonneg _)
  have hU₂_nn : 0 ≤ U₂ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hβ₁ _) (mul_nonneg h2p_nn (sq_nonneg _))
  have hU₃_nn : 0 ≤ U₃ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hβ₁ _)
    (div_nonneg (mul_nonneg hpaff.exponent_nonneg (sq_nonneg _)) zero_le_two))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  set S : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ∑ k ∈ Finset.range (t + 1), (cfg.beta1 ^ (t - k)) • dNoise k ω
  have hS_L2 : MemLp S 2 ℙ :=
    (show S = weightedNoiseSum (fun k _ ↦ cfg.beta1 ^ (t - k)) dNoise (t + 1) from by
      ext ω; rw [weightedNoiseSum_def]) ▸
      memLp_weightedNoiseSum (fun k ↦ (hdNoise_L2 k).const_smul (cfg.beta1 ^ (t - k))) (t + 1)
  have hvar_sum : ∫ ω, ‖S ω‖ ^ 2 ∂ℙ ≤ U₁ + U₂ + U₃ := by
    have hms := (hdNoise.smul_deterministic
      (fun k ↦ cfg.beta1 ^ (t - k))).integral_norm_martingaleSum_sq_eq
      (fun k ↦ (hdNoise_L2 k).const_smul (cfg.beta1 ^ (t - k))) (t + 1)
    simp_rw [martingaleSum_def] at hms; rw [hms]
    simp_rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ₁ _), mul_pow, ← pow_mul,
      mul_comm (t - _) 2, integral_const_mul]
    calc ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) * ∫ ω, ‖dNoise k ω‖ ^ 2 ∂ℙ
        ≤ ∑ k ∈ Finset.range (t + 1), (cfg.beta1 ^ (2 * (t - k)) * σ₀ ^ 2 +
            cfg.beta1 ^ (2 * (t - k)) * ((2 - p) / 2 * σ₁ ^ 2) +
            cfg.beta1 ^ (2 * (t - k)) * (p * σ₁ ^ 2 / 2) * G₂ k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hcomb : ∫ ω, ‖dNoise k ω‖ ^ 2 ∂ℙ ≤
              σ₀ ^ 2 + (2 - p) / 2 * σ₁ ^ 2 + (p * σ₁ ^ 2 / 2) * G₂ k := by
            nlinarith [hpaff.integral_sq_le k, hrpow_int k, sq_nonneg σ₁]
          linarith [mul_le_mul_of_nonneg_left hcomb (pow_nonneg hβ₁ (2 * (t - k)))]
      _ = U₁ + U₂ + U₃ := by simp only [U₁, U₂, U₃, Finset.sum_add_distrib]
  have hsqrt_sum : Real.sqrt (∫ ω, ‖S ω‖ ^ 2 ∂ℙ) ≤ Real.sqrt U₁ + Real.sqrt U₂ + Real.sqrt U₃ :=
    (Real.sqrt_le_sqrt hvar_sum).trans
      ((sqrt_add_le_sqrt_add_sqrt (add_nonneg hU₁_nn hU₂_nn) hU₃_nn).trans
        (add_le_add (sqrt_add_le_sqrt_add_sqrt hU₁_nn hU₂_nn) le_rfl))
  have hgeom_t :
      ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) ≤ 1 / (1 - cfg.beta1 ^ 2) := by
    rw [show ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) =
        ∑ k ∈ Finset.range (t + 1), (cfg.beta1 ^ 2) ^ (t + 1 - 1 - k) from
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_mul, show t - k = t + 1 - 1 - k by omega]]
    exact sum_pow_sub_range_le hβ₁sq0 hβ₁sq1 (t + 1)
  have hratio_beta :
      (1 - cfg.beta1) / Real.sqrt (1 - cfg.beta1 ^ 2) ≤ Real.sqrt (1 - cfg.beta1) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt h1β₁sq.le,
      show (1 - cfg.beta1) ^ 2 / (1 - cfg.beta1 ^ 2) = (1 - cfg.beta1) / (1 + cfg.beta1) by
        rw [show 1 - cfg.beta1 ^ 2 = (1 - cfg.beta1) * (1 + cfg.beta1) by ring]
        field_simp [h1β₁.ne', (by linarith : (1 : ℝ) + cfg.beta1 ≠ 0)]]
    exact div_le_self h1β₁.le (by linarith)
  have hU₁_le : Real.sqrt U₁ ≤ σ₀ / Real.sqrt (1 - cfg.beta1 ^ 2) :=
    (Real.sqrt_le_left (div_nonneg hpaff.nonneg_left (Real.sqrt_nonneg _))).mpr (by
      rw [div_pow, Real.sq_sqrt h1β₁sq.le, div_eq_mul_inv, mul_comm (σ₀ ^ 2)]
      dsimp [U₁]; rw [← Finset.sum_mul, ← one_div (1 - cfg.beta1 ^ 2)]
      exact mul_le_mul_of_nonneg_right hgeom_t (sq_nonneg σ₀))
  have hU₂_le : Real.sqrt U₂ ≤ Real.sqrt ((2 - p) / 2) * σ₁ / Real.sqrt (1 - cfg.beta1 ^ 2) :=
    (Real.sqrt_le_left (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hpaff.nonneg_right)
      (Real.sqrt_nonneg _))).mpr (by
      rw [div_pow, mul_pow, Real.sq_sqrt h2p_nn, Real.sq_sqrt h1β₁sq.le, div_eq_mul_inv,
        mul_comm ((2 - p) / 2 * σ₁ ^ 2)]
      dsimp [U₂]; rw [← Finset.sum_mul, ← one_div (1 - cfg.beta1 ^ 2)]
      exact mul_le_mul_of_nonneg_right hgeom_t (mul_nonneg h2p_nn (sq_nonneg σ₁)))
  have hconst_le : (1 - cfg.beta1) * (Real.sqrt U₁ + Real.sqrt U₂) ≤
      Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p :=
    (mul_le_mul_of_nonneg_left (add_le_add hU₁_le hU₂_le) h1β₁.le).trans
      ((by rw [effectiveNoise_apply]; ring :
        (1 - cfg.beta1) * (σ₀ / Real.sqrt (1 - cfg.beta1 ^ 2) +
          Real.sqrt ((2 - p) / 2) * σ₁ / Real.sqrt (1 - cfg.beta1 ^ 2)) =
        ((1 - cfg.beta1) / Real.sqrt (1 - cfg.beta1 ^ 2)) * effectiveNoise σ₀ σ₁ p).le.trans
        (mul_le_mul_of_nonneg_right hratio_beta
          (effectiveNoise_nonneg hpaff.nonneg_left hpaff.nonneg_right)))
  simp_rw [norm_smul, Real.norm_of_nonneg h1β₁.le, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left
    ((integral_le_sqrt_integral_sq (fun ω ↦ ‖S ω‖) hS_L2.norm).trans hsqrt_sum) h1β₁.le]

private lemma momentum_noise_avg_le {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g)
    {T : ℕ} (hC₀ : σ₁ = 0 ∨ HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g))
    (hT : 0 < T) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖(1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
          (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ ≤
      Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
        C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) := by
  obtain ⟨hβ₁_lt, h1β₁, hβ₁sq0, hβ₁sq1, h1β₁sq⟩ := beta1_lt_and_sq_bounds hβ₁ hβ₂1 hβ
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set G₂ : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2 ∂ℙ
  set G₁ : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ∂ℙ
  set U₃ : ℕ → ℝ := fun t ↦
    ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) * (p * σ₁ ^ 2 / 2) * G₂ k
  have hU₃_nn : ∀ t, 0 ≤ U₃ t := fun t ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (mul_nonneg (pow_nonneg hβ₁ _)
      (div_nonneg (mul_nonneg hpaff.exponent_nonneg (sq_nonneg _)) zero_le_two))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_U₃ : ∑ t ∈ Finset.range T, U₃ t ≤
      ((p * σ₁ ^ 2 / 2) / (1 - cfg.beta1 ^ 2)) * ∑ k ∈ Finset.range T, G₂ k := by
    simp_rw [show ∀ t, U₃ t = ∑ k ∈ Finset.range (t + 1),
      (cfg.beta1 ^ 2) ^ (t - k) * ((p * σ₁ ^ 2 / 2) * G₂ k) from
      fun t ↦ Finset.sum_congr rfl fun k _ ↦ by rw [pow_mul]; ring]
    have hbound := sum_range_sum_Iic_mul_le (a := fun k ↦ (p * σ₁ ^ 2 / 2) * G₂ k)
      hβ₁sq0 hβ₁sq1 (fun k ↦ mul_nonneg
        (div_nonneg (mul_nonneg hpaff.exponent_nonneg (sq_nonneg _)) zero_le_two)
        (integral_nonneg fun _ ↦ sq_nonneg _)) T
    rwa [← Finset.mul_sum, ← mul_assoc, one_div_mul_eq_div] at hbound
  have hinner : ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, U₃ t ≤
      ((p * σ₁ ^ 2 / 2) / (1 - cfg.beta1 ^ 2)) * ((∑ k ∈ Finset.range T, G₂ k) / T) :=
    (mul_le_mul_of_nonneg_left hsum_U₃ (by positivity)).trans_eq (by ring)
  have hp_div : 0 ≤ (p / 2) / (1 - cfg.beta1 ^ 2) :=
    div_nonneg (div_nonneg hpaff.exponent_nonneg zero_le_two) h1β₁sq.le
  have hsqrt_split :
      Real.sqrt (((p * σ₁ ^ 2 / 2) / (1 - cfg.beta1 ^ 2)) * ((∑ k ∈ Finset.range T, G₂ k) / T)) =
        σ₁ * Real.sqrt ((p / 2) / (1 - cfg.beta1 ^ 2)) *
          Real.sqrt ((∑ k ∈ Finset.range T, G₂ k) / T) := by
    rw [show ((p * σ₁ ^ 2 / 2) / (1 - cfg.beta1 ^ 2)) * ((∑ k ∈ Finset.range T, G₂ k) / T) =
        σ₁ ^ 2 * ((p / 2) / (1 - cfg.beta1 ^ 2)) * ((∑ k ∈ Finset.range T, G₂ k) / T) by ring,
      Real.sqrt_mul (mul_nonneg (sq_nonneg σ₁) hp_div),
      Real.sqrt_mul (sq_nonneg σ₁), Real.sqrt_sq hpaff.nonneg_right]
  have hpref : (1 - cfg.beta1) * Real.sqrt ((p / 2) / (1 - cfg.beta1 ^ 2)) ≤
      Real.sqrt (p * (1 - cfg.beta1)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hp_div,
      show (1 - cfg.beta1) ^ 2 * ((p / 2) / (1 - cfg.beta1 ^ 2)) =
        (p * (1 - cfg.beta1)) / (2 * (1 + cfg.beta1)) by
        rw [show 1 - cfg.beta1 ^ 2 = (1 - cfg.beta1) * (1 + cfg.beta1) by ring]
        field_simp [h1β₁.ne', (by linarith : (1 : ℝ) + cfg.beta1 ≠ 0)]]
    exact div_le_self (mul_nonneg hpaff.exponent_nonneg h1β₁.le) (by linarith)
  have hC₀_term : σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
      Real.sqrt ((∑ k ∈ Finset.range T, G₂ k) / T) ≤
      C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) * (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, G₁ t) := by
    rcases hC₀ with rfl | hC₀'
    · simp
    · have hb := hC₀'.bound; rw [mul_div_assoc] at hb
      have hb' : Real.sqrt ((∑ k ∈ Finset.range T, G₂ k) / T) ≤
          C₀ * (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, G₁ t) := by
        simpa only [G₂, G₁, one_div, inv_mul_eq_div] using hb
      calc σ₁ * Real.sqrt (p * (1 - cfg.beta1)) * Real.sqrt ((∑ k ∈ Finset.range T, G₂ k) / T)
          ≤ σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
              (C₀ * (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, G₁ t)) :=
            mul_le_mul_of_nonneg_left hb' (mul_nonneg hpaff.nonneg_right (Real.sqrt_nonneg _))
        _ = C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
              (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, G₁ t) := by ring
  have havg_U₃ :
      ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, (1 - cfg.beta1) * Real.sqrt (U₃ t) ≤
        C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, G₁ t) := by
    calc ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, (1 - cfg.beta1) * Real.sqrt (U₃ t)
        = (1 - cfg.beta1) * (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, Real.sqrt (U₃ t)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 - cfg.beta1) * Real.sqrt (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, U₃ t) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_range_le hU₃_nn hT) h1β₁.le
      _ ≤ σ₁ * ((1 - cfg.beta1) * Real.sqrt ((p / 2) / (1 - cfg.beta1 ^ 2))) *
            Real.sqrt ((∑ k ∈ Finset.range T, G₂ k) / T) :=
          (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hinner).trans_eq hsqrt_split)
            h1β₁.le).trans_eq (by ring)
      _ ≤ σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
            Real.sqrt ((∑ k ∈ Finset.range T, G₂ k) / T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref hpaff.nonneg_right)
            (Real.sqrt_nonneg _)
      _ ≤ C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
            (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, G₁ t) := hC₀_term
  calc ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖(1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
          (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ
      ≤ ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, (Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
          (1 - cfg.beta1) * Real.sqrt (U₃ t)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
          momentum_noise_step_le hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg hpaff t) (by positivity)
    _ = Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
          ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, (1 - cfg.beta1) * Real.sqrt (U₃ t) := by
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1; field_simp [hTpos.ne']
    _ ≤ Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
          C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
            (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, G₁ t) := add_le_add le_rfl havg_U₃

private lemma drift_step_integral_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hgrad_int : ∀ k, Integrable (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) ℙ) (k : ℕ) :
    ∫ ω, ‖gradient F (adamIterate cfg x₀ g (k + 1) ω) -
      gradient F (adamIterate cfg x₀ g k ω)‖ ∂ℙ ≤
      (cfg.lr * adamRatioBound cfg * Real.sqrt d) *
        (effectiveSmoothness L₀ L₁ q +
          q * L₁ * ∫ ω, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ∂ℙ) := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hΔ_nn : 0 ≤ cfg.lr * adamRatioBound cfg * Real.sqrt d :=
    mul_nonneg (mul_nonneg hlr (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le) (Real.sqrt_nonneg d)
  have hint_rhs : Integrable (fun ω ↦ (cfg.lr * adamRatioBound cfg * Real.sqrt d) *
      (effectiveSmoothness L₀ L₁ q +
        q * L₁ * ‖gradient F (adamIterate cfg x₀ g k ω)‖)) ℙ :=
    ((integrable_const (effectiveSmoothness L₀ L₁ q)).add
      ((hgrad_int k).norm.const_mul (q * L₁))).const_mul _
  have hmono := integral_mono ((hgrad_int (k + 1)).sub (hgrad_int k)).norm hint_rhs fun ω ↦ by
    have hlip := hF.norm_gradient_sub_le (adamIterate cfg x₀ g k ω)
      (adamIterate cfg x₀ g (k + 1) ω)
    rw [norm_sub_rev (adamIterate cfg x₀ g k ω) (adamIterate cfg x₀ g (k + 1) ω)] at hlip
    have hstep := adamIterate_sub_norm_le cfg x₀ g k ω hlr hβ₁ hβ₂0 hβ₂1 hβ hε
    set gn : ℝ := ‖gradient F (adamIterate cfg x₀ g k ω)‖
    have hrpow := rpow_le_one_sub_add_mul (norm_nonneg _ : 0 ≤ gn)
      hF.exponent_nonneg hF.exponent_le_one
    have hs_nn : 0 ≤ L₀ + L₁ * gn ^ q :=
      add_nonneg hF.nonneg_left (mul_nonneg hF.nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    have hs_le : L₀ + L₁ * gn ^ q ≤ effectiveSmoothness L₀ L₁ q + q * L₁ * gn := by
      rw [effectiveSmoothness_apply]; nlinarith [hF.nonneg_right]
    exact (hlip.trans (mul_le_mul_of_nonneg_left hstep hs_nn)).trans
      ((mul_le_mul_of_nonneg_right hs_le hΔ_nn).trans_eq (mul_comm _ _))
  rw [integral_const_mul, integral_add (integrable_const _)
    ((hgrad_int k).norm.const_mul (q * L₁)), integral_const, probReal_univ, one_smul,
    integral_const_mul] at hmono
  exact hmono

private lemma momentum_drift_avg_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hg : ∀ k : ℕ, AEMeasurable (g k) ℙ) {T : ℕ} (hT : 0 < T) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖∑ k ∈ Finset.range t, (cfg.beta1 ^ (t - k)) •
          (gradient F (adamIterate cfg x₀ g (k + 1) ω) -
            gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ ≤
      (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * effectiveSmoothness L₀ L₁ q) /
        (1 - cfg.beta1) +
      (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * q * L₁) / (1 - cfg.beta1) *
        (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have h1β₁ : 0 < 1 - cfg.beta1 := sub_pos.mpr hβ₁_lt
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = cfg.lr * adamRatioBound cfg * Real.sqrt d := ⟨_, rfl⟩
  have hΔ_nn : 0 ≤ Δ := hΔ ▸
    mul_nonneg (mul_nonneg hlr (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le) (Real.sqrt_nonneg d)
  obtain ⟨Lhat, hLhat⟩ : ∃ Lhat : ℝ, Lhat = effectiveSmoothness L₀ L₁ q := ⟨_, rfl⟩
  have hLhat_nn : 0 ≤ Lhat :=
    hLhat ▸ effectiveSmoothness_nonneg hF.nonneg_left hF.nonneg_right hF.exponent_le_one
  obtain ⟨G₁, hG₁⟩ :
      ∃ G₁ : ℕ → ℝ, G₁ = fun k ↦ ∫ ω, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ∂ℙ := ⟨_, rfl⟩
  have hgrad_int : ∀ k, Integrable (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) ℙ := fun k ↦
    (hF.memLp_gradient_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg k 1).integrable le_rfl
  have hstep_t : ∀ t : ℕ,
      ∫ ω, ‖∑ k ∈ Finset.range t, (cfg.beta1 ^ (t - k)) •
        (gradient F (adamIterate cfg x₀ g (k + 1) ω) -
          gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ ≤
        ∑ k ∈ Finset.range t, cfg.beta1 ^ (t - k) * (Δ * (Lhat + q * L₁ * G₁ k)) := fun t ↦ by
    have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range t, cfg.beta1 ^ (t - k) *
        ‖gradient F (adamIterate cfg x₀ g (k + 1) ω) -
          gradient F (adamIterate cfg x₀ g k ω)‖) ℙ :=
      integrable_finsetSum (Finset.range t) fun k _ ↦
        ((hgrad_int (k + 1)).sub (hgrad_int k)).norm.const_mul (cfg.beta1 ^ (t - k))
    have hnorm_int : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range t, (cfg.beta1 ^ (t - k)) •
        (gradient F (adamIterate cfg x₀ g (k + 1) ω) -
          gradient F (adamIterate cfg x₀ g k ω))‖) ℙ :=
      (integrable_finsetSum (Finset.range t) fun k _ ↦
        ((hgrad_int (k + 1)).sub (hgrad_int k)).smul (cfg.beta1 ^ (t - k))).norm
    have hmono := integral_mono hnorm_int hsum_int fun ω ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ₁ _)])
    rw [integral_finsetSum (f := fun k ω ↦ cfg.beta1 ^ (t - k) *
        ‖gradient F (adamIterate cfg x₀ g (k + 1) ω) - gradient F (adamIterate cfg x₀ g k ω)‖)
      (Finset.range t) (fun k _ ↦
        ((hgrad_int (k + 1)).sub (hgrad_int k)).norm.const_mul _)] at hmono
    refine hmono.trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [integral_const_mul, hΔ, hLhat, hG₁]
    exact mul_le_mul_of_nonneg_left
      (drift_step_integral_le hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hgrad_int k) (pow_nonneg hβ₁ _)
  have hG₁_nn : ∀ k, 0 ≤ G₁ k := fun k ↦ by rw [hG₁]; exact integral_nonneg fun _ ↦ norm_nonneg _
  have hdouble := sum_range_sum_lt_mul_le hβ₁ hβ₁_lt (fun k ↦ mul_nonneg hΔ_nn
    (add_nonneg hLhat_nn (mul_nonneg (mul_nonneg hF.exponent_nonneg hF.nonneg_right)
      (hG₁_nn k)))) hT
  have htot :
      ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖∑ k ∈ Finset.range t, (cfg.beta1 ^ (t - k)) •
            (gradient F (adamIterate cfg x₀ g (k + 1) ω) -
              gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ ≤
        (cfg.beta1 * Δ * Lhat) / (1 - cfg.beta1) +
          (cfg.beta1 * Δ * q * L₁) / (1 - cfg.beta1) *
            (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, G₁ t) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep_t t) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hdouble (by positivity)).trans_eq (by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
        field_simp [hTpos.ne', h1β₁.ne']))
  rw [hΔ, hLhat, hG₁] at htot; simpa only [mul_assoc] using htot

private lemma momentum_noise_step_le_of_conditional {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ) (t : ℕ) :
    ∫ ω, ‖(1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
      (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ ≤
      Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
        (1 - cfg.beta1) * ∫ ω, Real.sqrt (∑ k ∈ Finset.range (t + 1),
          cfg.beta1 ^ (2 * (t - k)) * (p * σ₁ ^ 2) *
            ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2) ∂ℙ := by
  obtain ⟨hβ₁_lt, h1β₁, hβ₁sq0, hβ₁sq1, h1β₁sq⟩ := beta1_lt_and_sq_bounds hβ₁ hβ₂1 hβ
  obtain ⟨hdNoise, hdNoise_L2⟩ := isMartingaleDifference_gradNoise hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦
    ((hsg.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable.aemeasurable
  have hgrad_L2 : ∀ k : ℕ, MemLp (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) 2 ℙ := fun k ↦
    hF.memLp_gradient_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae k 2
  have hgrad_sm : ∀ k : ℕ,
      StronglyMeasurable[ℱ k] (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) := fun k ↦
    hF.continuous_gradient.comp_stronglyMeasurable (hsg.stronglyAdapted k)
  set dNoise : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ g k ω - gradient F (adamIterate cfg x₀ g k ω)
  set w : ℕ → ℝ := fun k ↦ cfg.beta1 ^ (t - k)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ pow_nonneg hβ₁ _
  set c : ℕ → ℝ := fun k ↦ w k ^ 2 * (σ₀ ^ 2 + (2 - p) / 2 * σ₁ ^ 2)
  have h2p_nn : 0 ≤ (2 - p) / 2 := div_nonneg (sub_nonneg.mpr hpaff.exponent_le_two) zero_le_two
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg h2p_nn (sq_nonneg _)))
  set b : ℕ → Ω → ℝ := fun k ω ↦
    w k ^ 2 * (p * σ₁ ^ 2 / 2) * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2
  have hb_nn : ∀ k ω, 0 ≤ b k ω := fun k ω ↦
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (div_nonneg (mul_nonneg hpaff.exponent_nonneg (sq_nonneg _)) zero_le_two)) (sq_nonneg _)
  have hb_sm : ∀ k, StronglyMeasurable[ℱ k] (b k) := fun k ↦
    ((hgrad_sm k).norm.pow 2).const_mul _
  have hb_int : ∀ k, Integrable (b k) ℙ := fun k ↦
    ((hgrad_L2 k).integrable_norm_pow (by norm_num)).const_mul _
  set C_sum : ℝ := ∑ k ∈ Finset.range (t + 1), c k
  have hC_nn : 0 ≤ C_sum := Finset.sum_nonneg fun k _ ↦ hc_nn k
  set A : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, b j ω
  have hA_nn : ∀ k ω, 0 ≤ A k ω := fun k ω ↦ Finset.sum_nonneg fun j _ ↦ hb_nn j ω
  have hA_succ_sm : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)) := fun k ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range (k + 1)) fun j hj ↦
      (hb_sm j).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hA_int : ∀ k, Integrable (A k) ℙ := fun k ↦
    integrable_finsetSum (Finset.range k) fun j _ ↦ hb_int j
  set M : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ ∑ j ∈ Finset.range k, w j • dNoise j ω
  have hM_sm : ∀ k, StronglyMeasurable[ℱ k] (M k) := fun k ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range k) fun j hj ↦
      ((hdNoise.stronglyMeasurable_succ j).mono
        (ℱ.mono (Finset.mem_range.mp hj))).const_smul (w j)
  have hM_L2 : ∀ k, MemLp (M k) 2 ℙ := fun k ↦
    memLp_finsetSum (Finset.range k) fun j _ ↦ (hdNoise_L2 j).const_smul (w j)
  have hM_int_norm : ∀ k, Integrable (fun ω ↦ ‖M k ω‖) ℙ := fun k ↦
    ((hM_L2 k).integrable one_le_two).norm
  have hsqrt_A_int : Integrable (fun ω ↦ Real.sqrt (2 * A (t + 1) ω)) ℙ := by
    have hsm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (2 * A (t + 1) ω)) ℙ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        ((hA_int (t + 1)).const_mul 2).aestronglyMeasurable)
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add ((hA_int (t + 1)).const_mul 2)) hsm
      (ae_of_all ℙ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hx : 0 ≤ 2 * A (t + 1) ω := mul_nonneg zero_le_two (hA_nn (t + 1) ω)
    dsimp only [Pi.add_apply]
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg (2 * A (t + 1) ω)]
  have hM_le_sqrt :
      ∫ ω, ‖M (t + 1) ω‖ ∂ℙ ≤
        Real.sqrt C_sum + ∫ ω, Real.sqrt (2 * A (t + 1) ω) ∂ℙ := by
    refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
    set δ : ℝ := ε ^ 2
    have hδ_pos : 0 < δ := sq_pos_of_pos hε_pos
    set W : ℕ → Ω → ℝ := fun k ω ↦ Real.sqrt (C_sum + 2 * A k ω + δ)
    have hW_ge_δ : ∀ k ω, Real.sqrt δ ≤ W k ω := fun k ω ↦
      Real.sqrt_le_sqrt (by linarith [hC_nn, hA_nn k ω])
    have hW_ge_Cδ : ∀ k ω, Real.sqrt (C_sum + δ) ≤ W k ω := fun k ω ↦
      Real.sqrt_le_sqrt (by linarith [hA_nn k ω])
    have hW_pos : ∀ k ω, 0 < W k ω := fun k ω ↦
      lt_of_lt_of_le (Real.sqrt_pos.mpr hδ_pos) (hW_ge_δ k ω)
    have hW_mono : ∀ k ω, W k ω ≤ W (k + 1) ω := fun k ω ↦ by
      refine Real.sqrt_le_sqrt ?_
      have hsub : A (k + 1) ω = A k ω + b k ω := Finset.sum_range_succ _ k
      linarith [hb_nn k ω]
    have hW_succ_sm : ∀ k, StronglyMeasurable[ℱ k] (W (k + 1)) := fun k ↦
      Real.continuous_sqrt.comp_stronglyMeasurable
        ((((hA_succ_sm k).const_mul 2).const_add C_sum).add_const δ)
    have hW_sm : ∀ k, StronglyMeasurable[ℱ k] (W k) := fun k ↦ by
      cases k with
      | zero =>
        have h0 : W 0 = fun _ ↦ Real.sqrt (C_sum + δ) := funext fun ω ↦ by simp [W, A]
        rw [h0]; exact stronglyMeasurable_const
      | succ k => exact (hW_succ_sm k).mono (ℱ.mono k.le_succ)
    have hW_int : ∀ k, Integrable (W k) ℙ := fun k ↦ by
      refine Integrable.mono'
          ((integrable_const (1 + C_sum + δ)).add ((hA_int k).const_mul 2))
          ((hW_sm k).mono (ℱ.le k)).aestronglyMeasurable (ae_of_all ℙ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hW_pos k ω).le]
      have hx : 0 ≤ C_sum + 2 * A k ω + δ := by linarith [hC_nn, hA_nn k ω, hδ_pos]
      dsimp only [Pi.add_apply]
      nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg (C_sum + 2 * A k ω + δ)]
    set Z : ℕ → Ω → ℝ := fun k ω ↦ ‖M k ω‖ ^ 2 / W k ω
    have hZ_zero : ∀ ω, Z 0 ω = 0 := fun ω ↦ by simp [Z, M]
    have hZ_int : ∀ k, Integrable (Z k) ℙ := fun k ↦ by
      have hsm : AEStronglyMeasurable (Z k) ℙ := by
        have hrew : Z k = fun ω ↦ ‖M k ω‖ ^ 2 * (W k ω)⁻¹ := by
          ext ω; simp [Z, div_eq_mul_inv]
        rw [hrew]
        exact ((hM_L2 k).aestronglyMeasurable.norm.pow 2).mul
          ((hW_sm k).mono (ℱ.le k)).measurable.inv.stronglyMeasurable.aestronglyMeasurable
      refine Integrable.mono'
          (((hM_L2 k).integrable_norm_pow (by norm_num)).const_mul (Real.sqrt δ)⁻¹) hsm
          (ae_of_all ℙ fun ω ↦ ?_)
      have hW_nn : 0 ≤ W k ω := (hW_pos k ω).le
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hW_nn), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (Real.sqrt_pos.mpr hδ_pos) (hW_ge_δ k ω)) (sq_nonneg _)
    have hZ_step : ∀ k : ℕ,
        ∫ ω, Z (k + 1) ω ∂ℙ - ∫ ω, Z k ω ∂ℙ ≤
          ∫ ω, (c k + b k ω) / W (k + 1) ω ∂ℙ := fun k ↦ by
      have hW_inv_sm : StronglyMeasurable[ℱ k] (fun ω ↦ (W (k + 1) ω)⁻¹) :=
        (hW_succ_sm k).measurable.inv.stronglyMeasurable
      set X : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (W (k + 1) ω)⁻¹ • M k ω
      have hX_sm : StronglyMeasurable[ℱ k] X := hW_inv_sm.smul (hM_sm k)
      have hX_L2 : MemLp X 2 ℙ := by
        refine (hM_L2 k).of_le_mul (c := (Real.sqrt δ)⁻¹)
          ((hX_sm.mono (ℱ.le k)).aestronglyMeasurable) (ae_of_all ℙ fun ω ↦ ?_)
        simp only [X, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hW_pos (k + 1) ω)]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hδ_pos) (hW_ge_δ (k + 1) ω)) (norm_nonneg _)
      have hX_inner_int : Integrable (fun ω ↦ 2 * ⟪X ω, w k • dNoise k ω⟫_ℝ) ℙ :=
        ((hdNoise.smul_deterministic w).integrable_inner_left hX_L2
          ((hdNoise_L2 k).const_smul (w k))).const_mul 2
      have hX_inner_zero : ∫ ω, 2 * ⟪X ω, w k • dNoise k ω⟫_ℝ ∂ℙ = 0 := by
        rw [integral_const_mul,
          (hdNoise.smul_deterministic w).integral_inner_left_eq_zero hX_sm hX_L2
            ((hdNoise_L2 k).const_smul (w k)),
          mul_zero]
      set hwW : Ω → ℝ := fun ω ↦ (W (k + 1) ω)⁻¹ * w k ^ 2
      have hwW_sm : StronglyMeasurable[ℱ k] hwW := hW_inv_sm.mul_const (w k ^ 2)
      have hwW_nn : ∀ ω, 0 ≤ hwW ω := fun ω ↦
        mul_nonneg (inv_nonneg.mpr (hW_pos _ ω).le) (sq_nonneg _)
      have hd_sq_int : Integrable (fun ω ↦ ‖dNoise k ω‖ ^ 2) ℙ := hpaff.integrable_noise_sq k
      have hprod_d_int : Integrable (hwW * fun ω ↦ ‖dNoise k ω‖ ^ 2) ℙ := by
        refine Integrable.mono' (hd_sq_int.const_mul ((Real.sqrt δ)⁻¹ * w k ^ 2))
          (((hwW_sm.mono (ℱ.le k)).aestronglyMeasurable).mul hd_sq_int.aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ ?_)
        rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hwW_nn ω) (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hδ_pos) (hW_ge_δ (k + 1) ω)) (sq_nonneg _)
      have hrpow_rhs_int :
          Integrable (fun ω ↦ σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ p) ℙ :=
        (integrable_const (σ₀ ^ 2)).add (hpaff.integrable_grad_pow k)
      have hprod_rhs_int :
          Integrable (hwW * fun ω ↦ σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ p)
            ℙ := by
        refine Integrable.mono' (hrpow_rhs_int.const_mul ((Real.sqrt δ)⁻¹ * w k ^ 2))
          (((hwW_sm.mono (ℱ.le k)).aestronglyMeasurable).mul hrpow_rhs_int.aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ ?_)
        have hrhs_nn : 0 ≤ σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ p := by
          positivity
        rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hwW_nn ω) hrhs_nn)]
        refine mul_le_mul_of_nonneg_right ?_ hrhs_nn
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hδ_pos) (hW_ge_δ (k + 1) ω)) (sq_nonneg _)
      have hcb_int : Integrable (fun ω ↦ (c k + b k ω) / W (k + 1) ω) ℙ := by
        have hsum_int : Integrable (fun ω ↦ c k + b k ω) ℙ :=
          (integrable_const (c k)).add (hb_int k)
        have hsm : AEStronglyMeasurable (fun ω ↦ (c k + b k ω) / W (k + 1) ω) ℙ := by
          have hrew : (fun ω ↦ (c k + b k ω) / W (k + 1) ω) =
              fun ω ↦ (c k + b k ω) * (W (k + 1) ω)⁻¹ := by
            ext ω; simp [div_eq_mul_inv]
          rw [hrew]
          exact hsum_int.aestronglyMeasurable.mul
            ((hW_inv_sm.mono (ℱ.le k)).aestronglyMeasurable)
        refine Integrable.mono' (hsum_int.const_mul (Real.sqrt δ)⁻¹) hsm
          (ae_of_all ℙ fun ω ↦ ?_)
        have hcb_nn : 0 ≤ c k + b k ω := add_nonneg (hc_nn k) (hb_nn k ω)
        rw [Real.norm_of_nonneg (div_nonneg hcb_nn (hW_pos _ ω).le), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hδ_pos) (hW_ge_δ (k + 1) ω)) hcb_nn
      have hcond_le :
          ∫ ω, hwW ω * ‖dNoise k ω‖ ^ 2 ∂ℙ ≤
            ∫ ω, (c k + b k ω) / W (k + 1) ω ∂ℙ := by
        have hcond_eq :
            ∫ ω, hwW ω * ‖dNoise k ω‖ ^ 2 ∂ℙ =
              ∫ ω, hwW ω * ℙ[fun ω' ↦ ‖dNoise k ω'‖ ^ 2 | ℱ k] ω ∂ℙ := by
          rw [← integral_condExp (ℱ.le k)]
          exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hwW_sm hprod_d_int
            hd_sq_int)
        have hcond_ae :
            (fun ω ↦ hwW ω * ℙ[fun ω' ↦ ‖dNoise k ω'‖ ^ 2 | ℱ k] ω) ≤ᵐ[ℙ]
              fun ω ↦ hwW ω * (σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ p) := by
          filter_upwards [hpaff.condExp_sq_le k] with ω hω
          exact mul_le_mul_of_nonneg_left hω (hwW_nn ω)
        have hcond_int :
            Integrable (fun ω ↦ hwW ω * ℙ[fun ω' ↦ ‖dNoise k ω'‖ ^ 2 | ℱ k] ω) ℙ := by
          have heq := condExp_mul_of_stronglyMeasurable_left hwW_sm hprod_d_int hd_sq_int
          exact (integrable_condExp (μ := ℙ) (m := ℱ k)
            (f := hwW * fun ω ↦ ‖dNoise k ω‖ ^ 2)).congr heq
        have h1 := integral_mono_ae hcond_int hprod_rhs_int hcond_ae
        have h2 :
            ∫ ω, hwW ω * (σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ p) ∂ℙ ≤
              ∫ ω, (c k + b k ω) / W (k + 1) ω ∂ℙ := by
          refine integral_mono hprod_rhs_int hcb_int fun ω ↦ ?_
          have hrpow := rpow_le_two_sub_div_two_add
            (norm_nonneg (gradient F (adamIterate cfg x₀ g k ω)))
            hpaff.exponent_nonneg hpaff.exponent_le_two
          have hlin : σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ p ≤
              σ₀ ^ 2 + (2 - p) / 2 * σ₁ ^ 2 +
                (p * σ₁ ^ 2 / 2) * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2 := by
            nlinarith [sq_nonneg σ₁]
          refine (mul_le_mul_of_nonneg_left hlin (hwW_nn ω)).trans_eq ?_
          simp only [hwW, c, b, div_eq_inv_mul]
          ring
        exact hcond_eq ▸ h1.trans h2
      have hpt_step : ∀ ω,
          Z (k + 1) ω - Z k ω ≤
            2 * ⟪X ω, w k • dNoise k ω⟫_ℝ + hwW ω * ‖dNoise k ω‖ ^ 2 := fun ω ↦ by
        have hW_pos1 : 0 < W (k + 1) ω := hW_pos (k + 1) ω
        have hZ_k_le : ‖M k ω‖ ^ 2 / W (k + 1) ω ≤ ‖M k ω‖ ^ 2 / W k ω :=
          div_le_div_of_nonneg_left (sq_nonneg _) (hW_pos k ω) (hW_mono k ω)
        have hnorm_sq : ‖M (k + 1) ω‖ ^ 2 - ‖M k ω‖ ^ 2 =
            2 * ⟪M k ω, w k • dNoise k ω⟫_ℝ + ‖w k • dNoise k ω‖ ^ 2 := by
          have hMs : M (k + 1) ω = M k ω + w k • dNoise k ω := Finset.sum_range_succ _ k
          rw [hMs, norm_add_sq_real]; ring
        have hdiff_le : Z (k + 1) ω - Z k ω ≤
            (‖M (k + 1) ω‖ ^ 2 - ‖M k ω‖ ^ 2) / W (k + 1) ω := by
          dsimp [Z]; rw [sub_div]; linarith
        refine hdiff_le.trans_eq ?_
        rw [hnorm_sq, div_eq_inv_mul, mul_add]
        have hns : ‖w k • dNoise k ω‖ ^ 2 = w k ^ 2 * ‖dNoise k ω‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (hw_nn k), mul_pow]
        have hin : (W (k + 1) ω)⁻¹ * (2 * ⟪M k ω, w k • dNoise k ω⟫_ℝ) =
            2 * ⟪X ω, w k • dNoise k ω⟫_ℝ := by
          simp only [X, real_inner_smul_left]; ring
        rw [hin, hns]; simp only [hwW]; ring
      have hmono := integral_mono ((hZ_int (k + 1)).sub (hZ_int k))
        (hX_inner_int.add hprod_d_int) hpt_step
      dsimp only [Pi.sub_apply, Pi.add_apply] at hmono
      rw [integral_sub (hZ_int (k + 1)) (hZ_int k),
        integral_add hX_inner_int hprod_d_int, hX_inner_zero, zero_add] at hmono
      exact hmono.trans hcond_le
    have hsum_steps :
        ∫ ω, Z (t + 1) ω ∂ℙ ≤
          ∑ k ∈ Finset.range (t + 1), ∫ ω, (c k + b k ω) / W (k + 1) ω ∂ℙ := by
      have htele :
          ∑ k ∈ Finset.range (t + 1), (∫ ω, Z (k + 1) ω ∂ℙ - ∫ ω, Z k ω ∂ℙ) =
            ∫ ω, Z (t + 1) ω ∂ℙ := by
        rw [Finset.sum_range_sub (fun k ↦ ∫ ω, Z k ω ∂ℙ) (t + 1)]
        have h0 : ∫ ω, Z 0 ω ∂ℙ = 0 := by simp [hZ_zero]
        rw [h0, sub_zero]
      exact htele ▸ Finset.sum_le_sum fun k _ ↦ hZ_step k
    have hcb_int_k : ∀ k, Integrable (fun ω ↦ (c k + b k ω) / W (k + 1) ω) ℙ := fun k ↦ by
      have hsum_int : Integrable (fun ω ↦ c k + b k ω) ℙ :=
        (integrable_const (c k)).add (hb_int k)
      have hsm : AEStronglyMeasurable (fun ω ↦ (c k + b k ω) / W (k + 1) ω) ℙ := by
        have hrew : (fun ω ↦ (c k + b k ω) / W (k + 1) ω) =
            fun ω ↦ (c k + b k ω) * (W (k + 1) ω)⁻¹ := by
          ext ω; simp [div_eq_mul_inv]
        rw [hrew]
        exact hsum_int.aestronglyMeasurable.mul
          ((hW_succ_sm k).mono (ℱ.le k)).measurable.inv.stronglyMeasurable.aestronglyMeasurable
      refine Integrable.mono' (hsum_int.const_mul (Real.sqrt δ)⁻¹) hsm
        (ae_of_all ℙ fun ω ↦ ?_)
      have hcb_nn : 0 ≤ c k + b k ω := add_nonneg (hc_nn k) (hb_nn k ω)
      rw [Real.norm_of_nonneg (div_nonneg hcb_nn (hW_pos _ ω).le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (Real.sqrt_pos.mpr hδ_pos) (hW_ge_δ (k + 1) ω)) hcb_nn
    have hrhs_int_le :
        ∑ k ∈ Finset.range (t + 1), ∫ ω, (c k + b k ω) / W (k + 1) ω ∂ℙ ≤
          ∫ ω, W (t + 1) ω ∂ℙ := by
      rw [← integral_finsetSum (Finset.range (t + 1)) fun k _ ↦ hcb_int_k k]
      refine integral_mono
          (integrable_finsetSum (Finset.range (t + 1)) fun k _ ↦ hcb_int_k k)
          (hW_int (t + 1)) fun ω ↦ ?_
      have h1_part :
          ∑ k ∈ Finset.range (t + 1), c k / W (k + 1) ω ≤ Real.sqrt (C_sum + δ) := by
        have hs1 : ∑ k ∈ Finset.range (t + 1), c k / W (k + 1) ω ≤
            ∑ k ∈ Finset.range (t + 1), c k / Real.sqrt (C_sum + δ) :=
          Finset.sum_le_sum fun k _ ↦
            div_le_div_of_nonneg_left (hc_nn k) (Real.sqrt_pos.mpr (by linarith))
              (hW_ge_Cδ (k + 1) ω)
        rw [← Finset.sum_div] at hs1
        have hsq_Cδ : Real.sqrt (C_sum + δ) * Real.sqrt (C_sum + δ) = C_sum + δ :=
          Real.mul_self_sqrt (by linarith)
        exact hs1.trans (div_le_of_le_mul₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          (by change C_sum ≤ _; linarith [hδ_pos, hsq_Cδ]))
      have h2_part :
          ∑ k ∈ Finset.range (t + 1), b k ω / W (k + 1) ω ≤
            W (t + 1) ω - Real.sqrt (C_sum + δ) := by
        have hstep_b : ∀ k, b k ω / W (k + 1) ω ≤ W (k + 1) ω - W k ω := fun k ↦ by
          have hW0 : 0 < W k ω := hW_pos k ω
          have hW1 : 0 < W (k + 1) ω := hW_pos (k + 1) ω
          have hsq_diff : W (k + 1) ω ^ 2 - W k ω ^ 2 = 2 * b k ω := by
            have hA_s : A (k + 1) ω = A k ω + b k ω := Finset.sum_range_succ _ k
            rw [Real.sq_sqrt (by linarith [hC_nn, hA_nn (k + 1) ω, hδ_pos]),
              Real.sq_sqrt (by linarith [hC_nn, hA_nn k ω, hδ_pos]), hA_s]
            ring
          have hprod : (W (k + 1) ω - W k ω) * (W (k + 1) ω + W k ω) = 2 * b k ω := by
            linarith [hsq_diff]
          have hsum_le : W (k + 1) ω + W k ω ≤ 2 * W (k + 1) ω := by linarith [hW_mono k ω]
          have hdiff_nn : 0 ≤ W (k + 1) ω - W k ω := sub_nonneg.mpr (hW_mono k ω)
          rw [div_le_iff₀ hW1]
          nlinarith
        have htele_W : ∑ k ∈ Finset.range (t + 1), (W (k + 1) ω - W k ω) =
            W (t + 1) ω - Real.sqrt (C_sum + δ) := by
          rw [Finset.sum_range_sub (fun k ↦ W k ω) (t + 1)]
          simp [W, A]
        exact (Finset.sum_le_sum fun k _ ↦ hstep_b k).trans_eq htele_W
      calc ∑ k ∈ Finset.range (t + 1), (c k + b k ω) / W (k + 1) ω
          = ∑ k ∈ Finset.range (t + 1), (c k / W (k + 1) ω + b k ω / W (k + 1) ω) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [add_div]
        _ = (∑ k ∈ Finset.range (t + 1), c k / W (k + 1) ω) +
              (∑ k ∈ Finset.range (t + 1), b k ω / W (k + 1) ω) := Finset.sum_add_distrib
        _ ≤ Real.sqrt (C_sum + δ) + (W (t + 1) ω - Real.sqrt (C_sum + δ)) :=
            add_le_add h1_part h2_part
        _ = W (t + 1) ω := by ring
    have hZ_le_W : ∫ ω, Z (t + 1) ω ∂ℙ ≤ ∫ ω, W (t + 1) ω ∂ℙ := hsum_steps.trans hrhs_int_le
    have h2M_le : ∫ ω, 2 * ‖M (t + 1) ω‖ ∂ℙ ≤ ∫ ω, (Z (t + 1) ω + W (t + 1) ω) ∂ℙ := by
      refine integral_mono ((hM_int_norm (t + 1)).const_mul 2)
        ((hZ_int (t + 1)).add (hW_int (t + 1))) fun ω ↦ ?_
      have hWp := hW_pos (t + 1) ω
      have hsq_nn : 0 ≤ (‖M (t + 1) ω‖ - W (t + 1) ω) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (‖M (t + 1) ω‖ - W (t + 1) ω) ^ 2 / W (t + 1) ω :=
        div_nonneg hsq_nn hWp.le
      have hid : (‖M (t + 1) ω‖ - W (t + 1) ω) ^ 2 / W (t + 1) ω =
          Z (t + 1) ω + W (t + 1) ω - 2 * ‖M (t + 1) ω‖ := by
        dsimp [Z]; field_simp [hWp.ne']; ring
      linarith
    rw [integral_const_mul, integral_add (hZ_int (t + 1)) (hW_int (t + 1))] at h2M_le
    have hM_le_W : ∫ ω, ‖M (t + 1) ω‖ ∂ℙ ≤ ∫ ω, W (t + 1) ω ∂ℙ := by linarith
    have hW_le_eps : ∫ ω, W (t + 1) ω ∂ℙ ≤
        Real.sqrt C_sum + ∫ ω, Real.sqrt (2 * A (t + 1) ω) ∂ℙ + ε := by
      have hrhs_int : Integrable (fun ω ↦ Real.sqrt C_sum + ε + Real.sqrt (2 * A (t + 1) ω)) ℙ :=
        (integrable_const _).add hsqrt_A_int
      have hmono := integral_mono (hW_int (t + 1)) hrhs_int fun ω ↦ by
        have h1 : W (t + 1) ω ≤ Real.sqrt (C_sum + δ) + Real.sqrt (2 * A (t + 1) ω) := by
          dsimp [W]
          rw [show C_sum + 2 * A (t + 1) ω + δ = (C_sum + δ) + 2 * A (t + 1) ω by ring]
          exact sqrt_add_le_sqrt_add_sqrt (by linarith) (mul_nonneg zero_le_two (hA_nn (t + 1) ω))
        have h2 : Real.sqrt (C_sum + δ) ≤ Real.sqrt C_sum + ε := by
          have h2' := sqrt_add_le_sqrt_add_sqrt hC_nn (sq_nonneg ε)
          rwa [Real.sqrt_sq hε_pos.le] at h2'
        linarith
      rw [integral_add (integrable_const _) hsqrt_A_int, integral_const, probReal_univ, one_smul]
        at hmono
      linarith
    exact hM_le_W.trans hW_le_eps
  set U₁ : ℝ := ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) * σ₀ ^ 2
  set U₂ : ℝ := ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) * ((2 - p) / 2 * σ₁ ^ 2)
  have hU₁_nn : 0 ≤ U₁ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hβ₁ _) (sq_nonneg _)
  have hU₂_nn : 0 ≤ U₂ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hβ₁ _) (mul_nonneg h2p_nn (sq_nonneg _))
  have hC_eq : C_sum = U₁ + U₂ := by
    simp only [C_sum, c, w, U₁, U₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, mul_comm (t - k) 2]; ring
  have hgeom_t :
      ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) ≤ 1 / (1 - cfg.beta1 ^ 2) := by
    rw [show ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (2 * (t - k)) =
        ∑ k ∈ Finset.range (t + 1), (cfg.beta1 ^ 2) ^ (t + 1 - 1 - k) from
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_mul, show t - k = t + 1 - 1 - k by omega]]
    exact sum_pow_sub_range_le hβ₁sq0 hβ₁sq1 (t + 1)
  have hratio_beta :
      (1 - cfg.beta1) / Real.sqrt (1 - cfg.beta1 ^ 2) ≤ Real.sqrt (1 - cfg.beta1) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt h1β₁sq.le,
      show (1 - cfg.beta1) ^ 2 / (1 - cfg.beta1 ^ 2) = (1 - cfg.beta1) / (1 + cfg.beta1) by
        rw [show 1 - cfg.beta1 ^ 2 = (1 - cfg.beta1) * (1 + cfg.beta1) by ring]
        field_simp [h1β₁.ne', (by linarith : (1 : ℝ) + cfg.beta1 ≠ 0)]]
    exact div_le_self h1β₁.le (by linarith)
  have hU₁_le : Real.sqrt U₁ ≤ σ₀ / Real.sqrt (1 - cfg.beta1 ^ 2) :=
    (Real.sqrt_le_left (div_nonneg hpaff.nonneg_left (Real.sqrt_nonneg _))).mpr (by
      rw [div_pow, Real.sq_sqrt h1β₁sq.le, div_eq_mul_inv, mul_comm (σ₀ ^ 2)]
      dsimp [U₁]; rw [← Finset.sum_mul, ← one_div (1 - cfg.beta1 ^ 2)]
      exact mul_le_mul_of_nonneg_right hgeom_t (sq_nonneg σ₀))
  have hU₂_le : Real.sqrt U₂ ≤ Real.sqrt ((2 - p) / 2) * σ₁ / Real.sqrt (1 - cfg.beta1 ^ 2) :=
    (Real.sqrt_le_left (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hpaff.nonneg_right)
      (Real.sqrt_nonneg _))).mpr (by
      rw [div_pow, mul_pow, Real.sq_sqrt h2p_nn, Real.sq_sqrt h1β₁sq.le, div_eq_mul_inv,
        mul_comm ((2 - p) / 2 * σ₁ ^ 2)]
      dsimp [U₂]; rw [← Finset.sum_mul, ← one_div (1 - cfg.beta1 ^ 2)]
      exact mul_le_mul_of_nonneg_right hgeom_t (mul_nonneg h2p_nn (sq_nonneg σ₁)))
  have hconst_le : (1 - cfg.beta1) * (Real.sqrt U₁ + Real.sqrt U₂) ≤
      Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p :=
    (mul_le_mul_of_nonneg_left (add_le_add hU₁_le hU₂_le) h1β₁.le).trans
      ((by rw [effectiveNoise_apply]; ring :
        (1 - cfg.beta1) * (σ₀ / Real.sqrt (1 - cfg.beta1 ^ 2) +
          Real.sqrt ((2 - p) / 2) * σ₁ / Real.sqrt (1 - cfg.beta1 ^ 2)) =
        ((1 - cfg.beta1) / Real.sqrt (1 - cfg.beta1 ^ 2)) * effectiveNoise σ₀ σ₁ p).le.trans
        (mul_le_mul_of_nonneg_right hratio_beta
          (effectiveNoise_nonneg hpaff.nonneg_left hpaff.nonneg_right)))
  have hsqrtC_le : Real.sqrt C_sum ≤ Real.sqrt U₁ + Real.sqrt U₂ := by
    rw [hC_eq]; exact sqrt_add_le_sqrt_add_sqrt hU₁_nn hU₂_nn
  have h2A_eq : ∀ ω, 2 * A (t + 1) ω = ∑ k ∈ Finset.range (t + 1),
      cfg.beta1 ^ (2 * (t - k)) * (p * σ₁ ^ 2) *
        ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2 := fun ω ↦ by
    simp only [A, b, w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, mul_comm (t - k) 2]; ring
  simp_rw [norm_smul, Real.norm_of_nonneg h1β₁.le, integral_const_mul]
  have hfin := mul_le_mul_of_nonneg_left hM_le_sqrt h1β₁.le
  simp_rw [h2A_eq] at hfin
  have h1 : (1 - cfg.beta1) * Real.sqrt C_sum ≤
      Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p :=
    (mul_le_mul_of_nonneg_left hsqrtC_le h1β₁.le).trans hconst_le
  change (1 - cfg.beta1) * ∫ ω, ‖M (t + 1) ω‖ ∂ℙ ≤ _
  linarith

private lemma momentum_noise_avg_le_of_conditional {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ)
    {T : ℕ} (hC₀ : HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g)) (hT : 0 < T) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖(1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
          (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ ≤
      Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
        C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) := by
  obtain ⟨hβ₁_lt, h1β₁, hβ₁sq0, hβ₁sq1, h1β₁sq⟩ := beta1_lt_and_sq_bounds hβ₁ hβ₂1 hβ
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦
    ((hsg.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable.aemeasurable
  have hgrad_L2 : ∀ k : ℕ, MemLp (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) 2 ℙ := fun k ↦
    hF.memLp_gradient_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae k 2
  have hgrad_int : ∀ k, Integrable (fun ω ↦ ‖gradient F (adamIterate cfg x₀ g k ω)‖) ℙ := fun k ↦
    ((hgrad_L2 k).integrable one_le_two).norm
  set V : ℕ → Ω → ℝ := fun t ω ↦
    ∑ k ∈ Finset.range (t + 1),
      cfg.beta1 ^ (2 * (t - k)) * (p * σ₁ ^ 2) * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2
  have hV_nn : ∀ t ω, 0 ≤ V t ω := fun t ω ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (mul_nonneg (pow_nonneg hβ₁ _) (mul_nonneg hpaff.exponent_nonneg (sq_nonneg _))) (sq_nonneg _)
  have hV_int : ∀ t, Integrable (V t) ℙ := fun t ↦
    integrable_finsetSum (Finset.range (t + 1)) fun k _ ↦
      ((hgrad_L2 k).integrable_norm_pow (by norm_num)).const_mul _
  have hsqrtV_int : ∀ t, Integrable (fun ω ↦ (1 - cfg.beta1) * Real.sqrt (V t ω)) ℙ := fun t ↦ by
    have hsm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (V t ω)) ℙ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (hV_int t).aestronglyMeasurable
    have hint : Integrable (fun ω ↦ Real.sqrt (V t ω)) ℙ := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hV_int t)) hsm
        (ae_of_all ℙ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [Real.sq_sqrt (hV_nn t ω), Real.sqrt_nonneg (V t ω)]
    exact hint.const_mul (1 - cfg.beta1)
  have hpref : (1 - cfg.beta1) * Real.sqrt (p / (1 - cfg.beta1 ^ 2)) ≤
      Real.sqrt (p * (1 - cfg.beta1)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hp_div : 0 ≤ p / (1 - cfg.beta1 ^ 2) := div_nonneg hpaff.exponent_nonneg h1β₁sq.le
    rw [mul_pow, Real.sq_sqrt hp_div,
      show (1 - cfg.beta1) ^ 2 * (p / (1 - cfg.beta1 ^ 2)) =
        (p * (1 - cfg.beta1)) / (1 + cfg.beta1) by
        rw [show 1 - cfg.beta1 ^ 2 = (1 - cfg.beta1) * (1 + cfg.beta1) by ring]
        field_simp [h1β₁.ne', (by linarith : (1 : ℝ) + cfg.beta1 ≠ 0)]]
    exact div_le_self (mul_nonneg hpaff.exponent_nonneg h1β₁.le) (by linarith)
  have hpt_avg : ∀ ω : Ω,
      ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, (1 - cfg.beta1) * Real.sqrt (V t ω) ≤
        C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g t ω)‖) := by
    intro ω
    have hsum_V : ∑ t ∈ Finset.range T, V t ω ≤
        ((p * σ₁ ^ 2) / (1 - cfg.beta1 ^ 2)) *
          ∑ k ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2 := by
      simp_rw [show ∀ t, V t ω = ∑ k ∈ Finset.range (t + 1),
        (cfg.beta1 ^ 2) ^ (t - k) * ((p * σ₁ ^ 2) * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2)
        from fun t ↦ Finset.sum_congr rfl fun k _ ↦ by rw [pow_mul]; ring]
      have hbd := sum_range_sum_Iic_mul_le
        (a := fun k ↦ (p * σ₁ ^ 2) * ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2)
        hβ₁sq0 hβ₁sq1 (fun k ↦ mul_nonneg (mul_nonneg hpaff.exponent_nonneg (sq_nonneg _))
          (sq_nonneg _)) T
      rwa [← Finset.mul_sum, ← mul_assoc, one_div_mul_eq_div] at hbd
    have hinner : ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, V t ω ≤
        ((p * σ₁ ^ 2) / (1 - cfg.beta1 ^ 2)) *
          ((∑ k ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2) / T) :=
      (mul_le_mul_of_nonneg_left hsum_V (by positivity)).trans_eq (by ring)
    have hsqrt_split :
        Real.sqrt (((p * σ₁ ^ 2) / (1 - cfg.beta1 ^ 2)) *
            ((∑ k ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2) / T)) =
          σ₁ * Real.sqrt (p / (1 - cfg.beta1 ^ 2)) *
            Real.sqrt
              ((∑ k ∈ Finset.range T,
                ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2) / T) := by
      have hp_div : 0 ≤ p / (1 - cfg.beta1 ^ 2) := div_nonneg hpaff.exponent_nonneg h1β₁sq.le
      rw [show ((p * σ₁ ^ 2) / (1 - cfg.beta1 ^ 2)) *
            ((∑ k ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2) / T) =
          σ₁ ^ 2 * (p / (1 - cfg.beta1 ^ 2)) *
            ((∑ k ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2) / T) by ring,
        Real.sqrt_mul (mul_nonneg (sq_nonneg σ₁) hp_div),
        Real.sqrt_mul (sq_nonneg σ₁), Real.sqrt_sq hpaff.nonneg_right]
    have hC₀_ω := hC₀.bound ω
    rw [mul_div_assoc] at hC₀_ω
    calc ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, (1 - cfg.beta1) * Real.sqrt (V t ω)
        = (1 - cfg.beta1) * (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, Real.sqrt (V t ω)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 - cfg.beta1) * Real.sqrt (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, V t ω) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_range_le (fun t ↦ hV_nn t ω) hT) h1β₁.le
      _ ≤ σ₁ * ((1 - cfg.beta1) * Real.sqrt (p / (1 - cfg.beta1 ^ 2))) *
            Real.sqrt ((∑ k ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2) / T) :=
          (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hinner).trans_eq hsqrt_split)
            h1β₁.le).trans_eq (by ring)
      _ ≤ σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
            Real.sqrt ((∑ k ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g k ω)‖ ^ 2) / T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref hpaff.nonneg_right)
            (Real.sqrt_nonneg _)
      _ ≤ σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
            (C₀ * ((∑ k ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g k ω)‖) / T)) :=
          mul_le_mul_of_nonneg_left hC₀_ω (mul_nonneg hpaff.nonneg_right (Real.sqrt_nonneg _))
      _ = C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
            (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g t ω)‖) := by
          ring
  have havg_V :
      ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ∫ ω, (1 - cfg.beta1) * Real.sqrt (V t ω) ∂ℙ ≤
        C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) := by
    have hL_int : Integrable (fun ω ↦
        ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, (1 - cfg.beta1) * Real.sqrt (V t ω)) ℙ :=
      (integrable_finsetSum (Finset.range T) fun t _ ↦ hsqrtV_int t).const_mul ((1 : ℝ) / T)
    have hR_int : Integrable (fun ω ↦ C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
        (((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ‖gradient F (adamIterate cfg x₀ g t ω)‖)) ℙ :=
      ((integrable_finsetSum (Finset.range T) fun t _ ↦ hgrad_int t).const_mul _).const_mul _
    have hmono := integral_mono hL_int hR_int hpt_avg
    rw [integral_const_mul, integral_finsetSum (Finset.range T) fun t _ ↦ hsqrtV_int t,
      integral_const_mul, integral_const_mul,
      integral_finsetSum (Finset.range T) fun t _ ↦ hgrad_int t] at hmono
    exact hmono
  calc ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖(1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
          (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ
      ≤ ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, (Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
          ∫ ω, (1 - cfg.beta1) * Real.sqrt (V t ω) ∂ℙ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ by
          simpa only [integral_const_mul] using
            momentum_noise_step_le_of_conditional hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg hpaff t)
          (by positivity)
    _ = Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
          ((1 : ℝ) / T) * ∑ t ∈ Finset.range T, ∫ ω, (1 - cfg.beta1) * Real.sqrt (V t ω) ∂ℙ := by
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1; field_simp [hTpos.ne']
    _ ≤ Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
          C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
            (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
              ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) := add_le_add le_rfl havg_V

private lemma momentum_error_avg_core {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ) (hT : 0 < T)
    (hnoise :
      ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖(1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
            (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ ≤
        Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
          C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
            (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
              ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ)) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
      ‖gradient F x₀‖ / (T * (1 - cfg.beta1)) +
        Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
        C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * effectiveSmoothness L₀ L₁ q) /
          (1 - cfg.beta1) +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * q * L₁) / (1 - cfg.beta1) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦
    ((hsg.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable.aemeasurable
  have hg_int : ∀ k : ℕ, Integrable (g k) ℙ := fun k ↦ (hsg.memLp k).integrable one_le_two
  have hgrad_int : ∀ k, Integrable (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) ℙ := fun k ↦
    (hF.memLp_gradient_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae k 1).integrable le_rfl
  have hm_int := integrable_adamFirstMoment cfg x₀ g hg_int
  have hstep_t : ∀ t : ℕ,
      ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
        cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖ +
          ∫ ω, ‖(1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
            (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ +
          ∫ ω, ‖∑ k ∈ Finset.range t, (cfg.beta1 ^ (t - k)) •
            (gradient F (adamIterate cfg x₀ g (k + 1) ω) -
              gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ := fun t ↦ by
    set B : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (1 - cfg.beta1) •
      ∑ k ∈ Finset.range (t + 1),
        (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))
    set C : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ k ∈ Finset.range t,
      (cfg.beta1 ^ (t - k)) •
        (gradient F (adamIterate cfg x₀ g (k + 1) ω) - gradient F (adamIterate cfg x₀ g k ω))
    have hB_int : Integrable (fun ω ↦ ‖B ω‖) ℙ := ((integrable_finsetSum (Finset.range (t + 1))
      fun k _ ↦ ((hg_int k).sub (hgrad_int k)).smul (cfg.beta1 ^ (t - k))).smul
      (1 - cfg.beta1)).norm
    have hC_int : Integrable (fun ω ↦ ‖C ω‖) ℙ := (integrable_finsetSum (Finset.range t)
      fun k _ ↦ ((hgrad_int (k + 1)).sub (hgrad_int k)).smul (cfg.beta1 ^ (t - k))).norm
    have hL_int : Integrable
        (fun ω ↦ ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖) ℙ :=
      ((hm_int t).sub (hgrad_int t)).norm
    have hR_int : Integrable
        (fun ω ↦ cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖ + ‖B ω‖ + ‖C ω‖) ℙ :=
      ((integrable_const (cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖)).add hB_int).add hC_int
    have hmono := integral_mono hL_int hR_int fun ω ↦ by
      rw [adamFirstMoment_sub_gradient_eq]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg hβ₁ _)])) le_rfl)
    rwa [integral_add (f := fun ω ↦ cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖ + ‖B ω‖)
        (g := fun ω ↦ ‖C ω‖) ((integrable_const _).add hB_int) hC_int,
      integral_add (f := fun _ ↦ cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖)
        (g := fun ω ↦ ‖B ω‖) (integrable_const _) hB_int,
      integral_const, probReal_univ, one_smul] at hmono
  have h1 := momentum_init_avg_le cfg x₀ F hβ₁ hβ₁_lt hT
  have h3 := momentum_drift_avg_le (x₀ := x₀) hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hg_ae hT
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_t t
  simp_rw [Finset.sum_add_distrib] at hsum
  linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 : ℝ) / T)]

/-- Combined average $L^1$ momentum tracking error bound (Eqs. (46)–(50) of Peng et al.):
under generalized $(L_0, L_1, q)$-smoothness, conditional $p$-affine variance, and literal
pathwise Condition 1, the average expected momentum tracking error
`((1 : ℝ) / T) * ∑ t ∈ range T, ∫ ω, ‖m_t(ω) - ∇F(x_t(ω))‖ ∂ℙ` is bounded in terms of the
initial gradient norm, effective noise `effectiveNoise σ₀ σ₁ p`, effective smoothness
`effectiveSmoothness L₀ L₁ q`, and average expected gradient norm. -/
theorem momentum_error_avg_le {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ)
    (hC₀ : HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g)) (hT : 0 < T) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
      ‖gradient F x₀‖ / (T * (1 - cfg.beta1)) +
        Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
        C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * effectiveSmoothness L₀ L₁ q) /
          (1 - cfg.beta1) +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * q * L₁) / (1 - cfg.beta1) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) :=
  momentum_error_avg_core hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg hT
    (momentum_noise_avg_le_of_conditional hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg hpaff hC₀ hT)

/-- Combined average $L^1$ momentum tracking error bound (Eqs. (46)–(50) of Peng et al.) under
the strictly weaker unconditional $p$-affine variance (`HasPAffineVariance`) and Condition 1 in
expectation (`HasExpectedGradNormRatioBound`). -/
theorem momentum_error_avg_le_of_expected {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ σ₁ p C₀ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hpaff : HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g)
    (hC₀ : HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g)) (hT : 0 < T) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
      ‖gradient F x₀‖ / (T * (1 - cfg.beta1)) +
        Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
        C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * effectiveSmoothness L₀ L₁ q) /
          (1 - cfg.beta1) +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * q * L₁) / (1 - cfg.beta1) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) :=
  momentum_error_avg_core hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg hT
    (momentum_noise_avg_le hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg hpaff (Or.inr hC₀) hT)

/-- Specialized average $L^1$ momentum tracking error bound under Assumption C.1
(`HasBoundedVariance σ₀`, where `σ₁ = 0` and `p = 0`), requiring no Condition 1 hypothesis. -/
theorem momentum_error_avg_le_of_boundedVariance {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q σ₀ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ ms.toMeasurableSpace} {T : ℕ}
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hsg : IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ)
    (hbdd : HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g) (hT : 0 < T) :
    ((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
      ‖gradient F x₀‖ / (T * (1 - cfg.beta1)) +
        Real.sqrt (1 - cfg.beta1) * σ₀ +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * effectiveSmoothness L₀ L₁ q) /
          (1 - cfg.beta1) +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt d * q * L₁) / (1 - cfg.beta1) *
          (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ) := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦
    ((hsg.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable.aemeasurable
  have hg_int : ∀ k : ℕ, Integrable (g k) ℙ := fun k ↦ (hsg.memLp k).integrable one_le_two
  have hgrad_int : ∀ k, Integrable (fun ω ↦ gradient F (adamIterate cfg x₀ g k ω)) ℙ := fun k ↦
    (hF.memLp_gradient_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae k 1).integrable le_rfl
  have hm_int := integrable_adamFirstMoment cfg x₀ g hg_int
  have hpaff := hbdd.hasPAffineVariance
  have hstep_t : ∀ t : ℕ,
      ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ ≤
        cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖ +
          ∫ ω, ‖(1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1),
            (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ +
          ∫ ω, ‖∑ k ∈ Finset.range t, (cfg.beta1 ^ (t - k)) •
            (gradient F (adamIterate cfg x₀ g (k + 1) ω) -
              gradient F (adamIterate cfg x₀ g k ω))‖ ∂ℙ := fun t ↦ by
    set B : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (1 - cfg.beta1) •
      ∑ k ∈ Finset.range (t + 1),
        (cfg.beta1 ^ (t - k)) • (g k ω - gradient F (adamIterate cfg x₀ g k ω))
    set C : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ k ∈ Finset.range t,
      (cfg.beta1 ^ (t - k)) •
        (gradient F (adamIterate cfg x₀ g (k + 1) ω) - gradient F (adamIterate cfg x₀ g k ω))
    have hB_int : Integrable (fun ω ↦ ‖B ω‖) ℙ := ((integrable_finsetSum (Finset.range (t + 1))
      fun k _ ↦ ((hg_int k).sub (hgrad_int k)).smul (cfg.beta1 ^ (t - k))).smul
      (1 - cfg.beta1)).norm
    have hC_int : Integrable (fun ω ↦ ‖C ω‖) ℙ := (integrable_finsetSum (Finset.range t)
      fun k _ ↦ ((hgrad_int (k + 1)).sub (hgrad_int k)).smul (cfg.beta1 ^ (t - k))).norm
    have hL_int : Integrable
        (fun ω ↦ ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖) ℙ :=
      ((hm_int t).sub (hgrad_int t)).norm
    have hR_int : Integrable
        (fun ω ↦ cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖ + ‖B ω‖ + ‖C ω‖) ℙ :=
      ((integrable_const (cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖)).add hB_int).add hC_int
    have hmono := integral_mono hL_int hR_int fun ω ↦ by
      rw [adamFirstMoment_sub_gradient_eq]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg hβ₁ _)])) le_rfl)
    rwa [integral_add (f := fun ω ↦ cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖ + ‖B ω‖)
        (g := fun ω ↦ ‖C ω‖) ((integrable_const _).add hB_int) hC_int,
      integral_add (f := fun _ ↦ cfg.beta1 ^ (t + 1) * ‖gradient F x₀‖)
        (g := fun ω ↦ ‖B ω‖) (integrable_const _) hB_int,
      integral_const, probReal_univ, one_smul] at hmono
  have h1 := momentum_init_avg_le cfg x₀ F hβ₁ hβ₁_lt hT
  have h2 := momentum_noise_avg_le (C₀ := 0) hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hsg hpaff (Or.inl rfl) hT
  simp only [effectiveNoise_apply, mul_zero, add_zero, zero_mul] at h2
  have h3 := momentum_drift_avg_le (x₀ := x₀) hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF hg_ae hT
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_t t
  simp_rw [Finset.sum_add_distrib] at hsum
  linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 : ℝ) / T)]

end MomentumTracking

end Papers.arxiv_2507_05966
