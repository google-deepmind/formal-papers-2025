module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_19231.JointModel
public import Papers.arxiv_2504_19231.ThirdOrderAsymptotics
public import Papers.arxiv_2504_19231.CriticalPointAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Global Minimizer Existence and `O(m^{1/6})` Asymptotics for Ridge Regression Split Sizing

Proves existence of integer global minimizers `p_star(m) ∈ {1, ..., m - 1}` of the expected
Integrity Metric on both `jointModelMeasure` and any probability space `(Ω, P)` carrying
independent Gaussian rows `X`, signal `b`, and noise `ε`, establishes
`p_star(m) - optimalTrainingSize n m = O(m^{1/6})` for EVERY global minimizer sequence, deduces
the two-term asymptotic limits and `p_star(m) / (m - p_star(m)) → 0` in
`theorem6_optimal_ridge_train_test_split`, and constructs both arbitrary `S.PosDef` and
explicit non-diagonal covariance joint non-vacuity witnesses for Section 4 (`arXiv:2504.19231v2`),
under standard Lean axioms.
-/

universe u

public section

noncomputable section

namespace Papers.arxiv_2504_19231

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped Asymptotics ENNReal NNReal MatrixOrder Topology

/-! ### 1. Global minimizer sequences and finite-sample existence -/

/-- Predicate stating that `p_star : ℕ → ℕ` eventually minimizes the single-space expected
Integrity Metric `jointIntegrityMetric m p _ S α c σ` over all nontrivial splits `1 ≤ p < m`. -/
def IsGlobalMinimizerSeq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (α c σ : ℝ)
    (p_star : ℕ → ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ hp_lt : p_star m < m, 1 ≤ p_star m ∧
    ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
      jointIntegrityMetric m (p_star m) (le_of_lt hp_lt) S α c σ ≤
        jointIntegrityMetric m p (le_of_lt hp) S α c σ

/-- Definitional unfolding of `IsGlobalMinimizerSeq`. -/
theorem isGlobalMinimizerSeq_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (α c σ : ℝ)
    (p_star : ℕ → ℕ) :
    IsGlobalMinimizerSeq S α c σ p_star ↔
      ∀ᶠ m : ℕ in atTop, ∃ hp_lt : p_star m < m, 1 ≤ p_star m ∧
        ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
          jointIntegrityMetric m (p_star m) (le_of_lt hp_lt) S α c σ ≤
            jointIntegrityMetric m p (le_of_lt hp) S α c σ :=
  Iff.rfl

/-- For every total sample size `2 ≤ m`, there exists an integer global minimizer
`p_star ∈ {1, ..., m - 1}` of `jointIntegrityMetric m p _ S α c σ`. -/
theorem exists_global_minimizer_jointIntegrityMetric (m : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (α c σ : ℝ) :
    ∃ (p_star : ℕ) (hp_lt : p_star < m), 1 ≤ p_star ∧
      ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
        jointIntegrityMetric m p_star (le_of_lt hp_lt) S α c σ ≤
          jointIntegrityMetric m p (le_of_lt hp) S α c σ := by
  let g : ℕ → ℝ := fun p ↦ if hp : p ≤ m then jointIntegrityMetric m p hp S α c σ else 0
  let s : Finset ℕ := Finset.Icc 1 (m - 1)
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  obtain ⟨p_star, hp_mem, hp_min⟩ := Finset.exists_min_image s g hs
  have hp_bounds := Finset.mem_Icc.1 hp_mem
  have hp_lt : p_star < m := by omega
  refine ⟨p_star, hp_lt, hp_bounds.1, fun p hp hp1 ↦ ?_⟩
  have hle := hp_min p (Finset.mem_Icc.2 ⟨hp1, by omega⟩)
  change (if h : p_star ≤ m then jointIntegrityMetric m p_star h S α c σ else 0) ≤
    (if h : p ≤ m then jointIntegrityMetric m p h S α c σ else 0) at hle
  rw [dite_eq_left (le_of_lt hp_lt), dite_eq_left (le_of_lt hp)] at hle
  exact hle

/-- On any probability space `(Ω, P)` carrying independent Gaussian rows `X`, signal `b`, and
noise `ε`, there exists an integer global minimizer `p_star ∈ {1, ..., m - 1}` of the literal
single-space expected Integrity Metric loss for every `2 ≤ m`. -/
theorem exists_global_minimizer_fullIntegrityMetricLoss {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m : ℕ) (hm : 2 ≤ m) {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (c σ : ℝ)
    {X : Ω → Matrix (Fin m) (Fin n) ℝ} {b : Ω → EuclideanSpace ℝ (Fin n)}
    {ε : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : HasGaussianRows P X S)
    (hb : HasLaw b (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hε : HasLaw ε (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) P)
    (hX_ind : IndepFun X (fun ω ↦ (b ω, ε ω)) P)
    (hbε_ind : IndepFun b ε P) :
    ∃ (p_star : ℕ) (hp_lt : p_star < m), 1 ≤ p_star ∧
      ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
        (∫ ω, fullIntegrityMetricLoss (le_of_lt hp_lt) (X ω) α σ (b ω).ofLp (ε ω).ofLp ∂P) ≤
          ∫ ω, fullIntegrityMetricLoss (le_of_lt hp) (X ω) α σ (b ω).ofLp (ε ω).ofLp ∂P := by
  have hLaw := hasLaw_jointModelMeasure_of_indep hX hb hε hX_ind hbε_ind
  obtain ⟨p_star, hp_lt, hp1, hmin⟩ :=
    exists_global_minimizer_jointIntegrityMetric m hm S α c σ
  refine ⟨p_star, hp_lt, hp1, fun p hp hp1' ↦ ?_⟩
  rw [expect_fullIntegrityMetricLoss_eq_integrityMetric (by omega) hp_lt hS hα c σ hLaw,
    expect_fullIntegrityMetricLoss_eq_integrityMetric (by omega) hp hS hα c σ hLaw,
    ← jointIntegrityMetric_eq_integrityMetric (by omega) hp_lt hS hα c σ,
    ← jointIntegrityMetric_eq_integrityMetric (by omega) hp hS hα c σ]
  exact hmin p hp hp1'

/-- Any sequence `p_star : ℕ → ℕ` that eventually minimizes the literal single-space expected
Integrity Metric loss on arbitrary probability spaces `(Ω m, P m)` over `1 ≤ p < m` satisfies
`IsGlobalMinimizerSeq S α c σ p_star`. -/
theorem isGlobalMinimizerSeq_of_fullIntegrityMetricLoss {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)} {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (c σ : ℝ)
    {X : ∀ m, Ω m → Matrix (Fin m) (Fin n) ℝ}
    {b : ∀ m, Ω m → EuclideanSpace ℝ (Fin n)}
    {ε : ∀ m, Ω m → EuclideanSpace ℝ (Fin m)}
    (hX : ∀ m, HasGaussianRows (P m) (X m) S)
    (hb : ∀ m, HasLaw (b m)
      (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P m))
    (hε : ∀ m, HasLaw (ε m) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) (P m))
    (hX_ind : ∀ m, IndepFun (X m) (fun ω ↦ (b m ω, ε m ω)) (P m))
    (hbε_ind : ∀ m, IndepFun (b m) (ε m) (P m))
    {p_star : ℕ → ℕ}
    (hp_min : ∀ᶠ m : ℕ in atTop, ∃ hp_lt : p_star m < m, 1 ≤ p_star m ∧
      ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
        (∫ ω, fullIntegrityMetricLoss (le_of_lt hp_lt) (X m ω) α σ
          (b m ω).ofLp (ε m ω).ofLp ∂P m) ≤
          ∫ ω, fullIntegrityMetricLoss (le_of_lt hp) (X m ω) α σ
            (b m ω).ofLp (ε m ω).ofLp ∂P m) :
    IsGlobalMinimizerSeq S α c σ p_star := by
  rw [isGlobalMinimizerSeq_def]
  filter_upwards [hp_min] with m ⟨hp_lt, hp1, hmin⟩
  have hLaw := hasLaw_jointModelMeasure_of_indep (hX m) (hb m) (hε m) (hX_ind m) (hbε_ind m)
  refine ⟨hp_lt, hp1, fun p hp hp1' ↦ ?_⟩
  have h1 := hmin p hp hp1'
  rw [expect_fullIntegrityMetricLoss_eq_integrityMetric (by omega) hp_lt hS hα c σ hLaw,
    expect_fullIntegrityMetricLoss_eq_integrityMetric (by omega) hp hS hα c σ hLaw,
    ← jointIntegrityMetric_eq_integrityMetric (by omega) hp_lt hS hα c σ,
    ← jointIntegrityMetric_eq_integrityMetric (by omega) hp hS hα c σ] at h1
  exact h1

/-! ### 2. Modular asymptotic helpers and `O(m^{1/6})` accuracy of global minimizers -/

private lemma optimalSplitCoeff1_pos' {n : ℕ} (hn : 0 < n) : 0 < optimalSplitCoeff1 n := by
  rw [optimalSplitCoeff1_def]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  positivity

private lemma tendsto_nat_rpow_neg_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-s)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun m : ℝ ↦ m ^ (-s)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hs)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with m hm
    exact (Real.rpow_neg hm s).symm
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma rpow_four_thirds_eq_sq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (4 / 3 : ℝ) = (x ^ (2 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_eight_thirds_eq_pow4 {x : ℝ} (hx : 0 ≤ x) :
    x ^ (8 / 3 : ℝ) = (x ^ (2 / 3 : ℝ)) ^ 4 := by
  rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 4, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_sq_eq_pow6 {x : ℝ} (hx : 0 ≤ x) :
    x ^ (2 : ℝ) = (x ^ (2 / 3 : ℝ)) ^ 3 := by
  rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_pow4_eq_pow6 {x : ℝ} (hx : 0 ≤ x) :
    x ^ (4 : ℝ) = (x ^ (2 / 3 : ℝ)) ^ 6 := by
  rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 6, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_seven_thirds_eq {x : ℝ} (hx : 0 < x) :
    x ^ (7 / 3 : ℝ) = x * (x ^ (2 / 3 : ℝ)) ^ 2 := by
  calc x ^ (7 / 3 : ℝ) = x ^ ((1 : ℝ) + (2 / 3 : ℝ) * (2 : ℕ)) := by norm_num
    _ = x * (x ^ (2 / 3 : ℝ)) ^ 2 := by
        rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_mul hx.le, Real.rpow_natCast]

private lemma rpow_five_thirds_eq {x : ℝ} (hx : 0 < x) :
    x ^ (5 / 3 : ℝ) = x * x ^ (2 / 3 : ℝ) := by
  calc x ^ (5 / 3 : ℝ) = x ^ ((1 : ℝ) + (2 / 3 : ℝ)) := by norm_num
    _ = x * x ^ (2 / 3 : ℝ) := by rw [Real.rpow_add hx, Real.rpow_one]

private lemma rpow_three_eq {x : ℝ} (hx : 0 < x) :
    x ^ (3 : ℝ) = x * (x ^ (2 / 3 : ℝ)) ^ 3 := by
  calc x ^ (3 : ℝ) = x ^ ((1 : ℝ) + (2 / 3 : ℝ) * (3 : ℕ)) := by norm_num
    _ = x * (x ^ (2 / 3 : ℝ)) ^ 3 := by
        rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_mul hx.le, Real.rpow_natCast]

private lemma thirdOrder_error_le_quad_fraction {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (C₃ K B : ℝ) (hK : 0 ≤ K)
    (hdom : |C₃| / (p : ℝ) + K / Real.sqrt (p : ℝ) + K / (p : ℝ) ≤ B) :
    |C₃| / (p : ℝ) ^ 3 + K * (((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + ((q : ℝ) * (p : ℝ) ^ 2)⁻¹) ≤
      B / (p : ℝ) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.2 hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hp0 (Nat.cast_le.2 hpq)
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hp0
  have h1 : |C₃| / (p : ℝ) ^ 3 = (|C₃| / (p : ℝ)) / (p : ℝ) ^ 2 := by
    field_simp [hp0.ne']
  have h2 : K * ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ ≤ (K / Real.sqrt (p : ℝ)) / (p : ℝ) ^ 2 := by
    have hrpow_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    have hrpow_eq : (p : ℝ) ^ (7 / 2 : ℝ) = (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_add hp0]
      norm_num
    have hden_le : Real.sqrt (p : ℝ) * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (7 / 2 : ℝ) := by
      rw [hrpow_eq]
      exact mul_le_mul_of_nonneg_right hrpow_le (sq_nonneg _)
    have hinv_le : ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ ≤ (Real.sqrt (p : ℝ) * (p : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (mul_pos hsqrt_pos (sq_pos_of_pos hp0)) hden_le
    refine (mul_le_mul_of_nonneg_left hinv_le hK).trans_eq ?_
    field_simp [hsqrt_pos.ne', hp0.ne']
  have h3 : K * ((q : ℝ) * (p : ℝ) ^ 2)⁻¹ ≤ (K / (p : ℝ)) / (p : ℝ) ^ 2 := by
    have hden_le : (p : ℝ) * (p : ℝ) ^ 2 ≤ (q : ℝ) * (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hpq) (sq_nonneg _)
    have hinv_le : ((q : ℝ) * (p : ℝ) ^ 2)⁻¹ ≤ ((p : ℝ) * (p : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (mul_pos hp0 (sq_pos_of_pos hp0)) hden_le
    refine (mul_le_mul_of_nonneg_left hinv_le hK).trans_eq ?_
    field_simp [hp0.ne']
  calc |C₃| / (p : ℝ) ^ 3 + K * (((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + ((q : ℝ) * (p : ℝ) ^ 2)⁻¹)
      = |C₃| / (p : ℝ) ^ 3 + K * ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + K * ((q : ℝ) * (p : ℝ) ^ 2)⁻¹ := by
          ring
    _ ≤ (|C₃| / (p : ℝ)) / (p : ℝ) ^ 2 + (K / Real.sqrt (p : ℝ)) / (p : ℝ) ^ 2 +
          (K / (p : ℝ)) / (p : ℝ) ^ 2 := by linarith
    _ = (|C₃| / (p : ℝ) + K / Real.sqrt (p : ℝ) + K / (p : ℝ)) / (p : ℝ) ^ 2 := by ring
    _ ≤ B / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right hdom (sq_nonneg _)

private lemma exists_uniform_leading_quad_bound {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ (P₁ : ℕ) (K : ℝ), n + 10 ≤ P₁ ∧ 1 ≤ P₁ ∧ 0 ≤ K ∧
      ∀ p q : ℕ, P₁ ≤ p → p ≤ q →
        |integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q| ≤
          σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2)) / (8 * (p : ℝ) ^ 2) ∧
        |integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q -
          integrityMetricThirdOrderCoeff n S α c σ / (p : ℝ) ^ 3| ≤
          K * (((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + ((q : ℝ) * (p : ℝ) ^ 2)⁻¹) := by
  obtain ⟨P₀, K, hP₀, hK, hbound⟩ := exists_uniform_thirdOrder_bound_integrityMetric hS hα c σ
  set C₃ := integrityMetricThirdOrderCoeff n S α c σ
  set N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hN : 0 < N := by dsimp only [N]; positivity
  have hlim1 : Tendsto (fun p : ℕ ↦ |C₃| / (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun p : ℕ ↦ K / Real.sqrt (p : ℝ)) atTop (𝓝 0) := by
    have hfun : (fun p : ℕ ↦ Real.sqrt (p : ℝ)) = (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ∘ Nat.cast := by
      ext p; exact Real.sqrt_eq_rpow _
    have hsq : Tendsto (fun p : ℕ ↦ Real.sqrt (p : ℝ)) atTop atTop := by
      rw [hfun]
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsq
  have hlim3 : Tendsto (fun p : ℕ ↦ K / (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun p : ℕ ↦ |C₃| / (p : ℝ) + K / Real.sqrt (p : ℝ) + K / (p : ℝ))
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hlim1.add hlim2).add hlim3
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (hlim.eventually (eventually_le_nhds (by positivity : 0 < σ ^ 4 * N / 8)))
  refine ⟨max (max P₀ 1) N₁, K,
    hP₀.trans ((le_max_left P₀ 1).trans (le_max_left _ _)),
    (le_max_right P₀ 1).trans (le_max_left _ _), hK, fun p q hp hpq ↦ ?_⟩
  have hp0 : P₀ ≤ p := (le_max_left P₀ 1).trans ((le_max_left _ _).trans hp)
  have hp1 : 1 ≤ p := (le_max_right P₀ 1).trans ((le_max_left _ _).trans hp)
  have hpN1 : N₁ ≤ p := (le_max_right _ _).trans hp
  have hb := hbound p q hp0 hpq
  refine ⟨?_, hb⟩
  set err := integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q - C₃ / (p : ℝ) ^ 3
  have htri : |integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q| ≤
      |err| + |C₃ / (p : ℝ) ^ 3| := by
    have heq : integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q =
        err + C₃ / (p : ℝ) ^ 3 := by dsimp only [err]; ring
    rw [heq]
    exact abs_add_le _ _
  rw [abs_div, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) 3 : 0 ≤ (p : ℝ) ^ 3)] at htri
  have hquad := thirdOrder_error_le_quad_fraction hp1 hpq C₃ K (σ ^ 4 * N / 8) hK (hN₁ p hpN1)
  have hdiv8 : (σ ^ 4 * N / 8) / (p : ℝ) ^ 2 = σ ^ 4 * N / (8 * (p : ℝ) ^ 2) := by ring
  linarith

private lemma eventual_ref_point_properties {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    (M₀ : ℕ) :
    let c₁ := optimalSplitCoeff1 n
    let p_crit (m : ℕ) := criticalPointLeadingNat hn hσ m
    let p_ref (m : ℕ) := Nat.floor (p_crit m)
    ∀ᶠ m : ℕ in atTop,
      1 ≤ (m : ℝ) ∧ M₀ + 1 ≤ p_ref m ∧ 2 * p_ref m ≤ m ∧
      |(p_ref m : ℝ) - p_crit m| ≤ 1 ∧
      (c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ) ≤ (p_ref m : ℝ) ∧
      (p_ref m : ℝ) ≤ 2 * c₁ * (m : ℝ) ^ (2 / 3 : ℝ) ∧
      p_crit m / 2 ≤ (p_ref m : ℝ) ∧ (p_ref m : ℝ) ≤ 2 * p_crit m ∧
      (m : ℝ) / 2 ≤ (m : ℝ) - (p_ref m : ℝ) ∧
      (m : ℝ) / 2 ≤ (m : ℝ) - p_crit m ∧
      p_crit m ≤ (m : ℝ) / 8 ∧
      (c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ) ≤ p_crit m ∧
      p_crit m ≤ 2 * c₁ * (m : ℝ) ^ (2 / 3 : ℝ) := by
  intro c₁ p_crit p_ref
  have hc₁ : 0 < c₁ := optimalSplitCoeff1_pos' hn
  have hlim : Tendsto (fun m : ℕ ↦ (c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hc₁)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop)
  have hev_big : ∀ᶠ m : ℕ in atTop,
      max ((M₀ + 2 : ℝ)) 2 ≤ (c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ) :=
    hlim.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_bounds_criticalPointLeading n hn hσ, hev_big,
    eventually_ge_atTop (max 2 (M₀ + 2))] with m hb hbig hm2
  rcases hb with ⟨hlo, hhi, hm8⟩
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpc_ge2 : 2 ≤ p_crit m := (le_max_right _ _).trans (hbig.trans hlo)
  have hpc_geM : (M₀ + 2 : ℝ) ≤ p_crit m := (le_max_left _ _).trans (hbig.trans hlo)
  have hpc_pos : 0 < p_crit m := by linarith
  have href_le : (p_ref m : ℝ) ≤ p_crit m := Nat.floor_le hpc_pos.le
  have href_gt : p_crit m - 1 < (p_ref m : ℝ) := Nat.sub_one_lt_floor (p_crit m)
  have habs : |(p_ref m : ℝ) - p_crit m| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have href_geM : M₀ + 1 ≤ p_ref m := by
    have : ((M₀ + 1 : ℕ) : ℝ) < (p_ref m : ℝ) := by push_cast; linarith
    exact Nat.le_of_lt (Nat.cast_lt.1 this)
  have href_half : p_crit m / 2 ≤ (p_ref m : ℝ) := by linarith
  have href_c4 : (c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ) ≤ (p_ref m : ℝ) := by linarith
  have href_m8 : (p_ref m : ℝ) ≤ (m : ℝ) / 8 := href_le.trans hm8
  have href_2m : 2 * p_ref m ≤ m := by
    have : (2 * (p_ref m : ℝ)) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hm1, href_geM, href_2m, habs, href_c4, href_le.trans hhi, href_half, by linarith,
    by linarith, by linarith, hm8, hlo, hhi⟩

private lemma ref_leading_diff_le_rpow_neg83 {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {m : ℕ} (hm1 : 1 ≤ (m : ℝ)) {p_ref : ℕ}
    (href_mem : (p_ref : ℝ) ∈ Ioo (0 : ℝ) (m : ℝ))
    (habs : |(p_ref : ℝ) - criticalPointLeadingNat hn hσ m| ≤ 1)
    (href_half : criticalPointLeadingNat hn hσ m / 2 ≤ (p_ref : ℝ))
    (href_2pc : (p_ref : ℝ) ≤ 2 * criticalPointLeadingNat hn hσ m)
    (hmp_ref : (m : ℝ) / 2 ≤ (m : ℝ) - (p_ref : ℝ))
    (hmp_crit : (m : ℝ) / 2 ≤ (m : ℝ) - criticalPointLeadingNat hn hσ m)
    (hpc_lo : (optimalSplitCoeff1 n / 2) * (m : ℝ) ^ (2 / 3 : ℝ) ≤
      criticalPointLeadingNat hn hσ m) :
    let c₁ := optimalSplitCoeff1 n
    let N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
    let C_diff : ℝ := σ ^ 4 * (60 * N * (16 / c₁ ^ 4) +
      (4 * N + 8 * (n : ℝ)) * (8 / c₁ ^ 3) + (16 * N + 32 * (n : ℝ) + 16))
    integrityMetricLeading n σ (m : ℝ) (p_ref : ℝ) -
      integrityMetricLeading n σ (m : ℝ) (criticalPointLeadingNat hn hσ m) ≤
      C_diff * (m : ℝ) ^ (-(8 / 3 : ℝ)) := by
  intro c₁ N C_diff
  have hc₁ : 0 < c₁ := optimalSplitCoeff1_pos' hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hN : 0 < N := by dsimp only [N]; positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  set p_crit := criticalPointLeadingNat hn hσ m
  have hdiff_sq : ((p_ref : ℝ) - p_crit) ^ 2 ≤ 1 := by
    have := (sq_le_sq (a := (p_ref : ℝ) - p_crit) (b := (1 : ℝ))).2 (by simpa [abs_one] using habs)
    linarith
  have hpc_eq : p_crit = criticalPointLeading hn hσ hm0 :=
    criticalPointLeadingNat_pos hn hσ (by exact_mod_cast hm0)
  have hquad := sub_criticalPointLeading_le_of_mem_Icc hn hσ hm1 href_mem
    (hpc_eq ▸ href_half) (hpc_eq ▸ href_2pc) hmp_ref (hpc_eq ▸ hmp_crit)
  rw [← hpc_eq] at hquad
  have h1 : ((p_ref : ℝ) - p_crit) ^ 2 / p_crit ^ 4 ≤
      (16 / c₁ ^ 4) * (m : ℝ) ^ (-(8 / 3 : ℝ)) := by
    have hden : ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 4 ≤ p_crit ^ 4 :=
      pow_le_pow_left₀ (by positivity) hpc_lo 4
    refine (div_le_div₀ zero_le_one hdiff_sq (by positivity) hden).trans_eq ?_
    rw [mul_pow, ← rpow_eight_thirds_eq_pow4 hm0.le, Real.rpow_neg hm0.le]
    field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 (8 / 3)).ne']
    norm_num
  have h2 : ((p_ref : ℝ) - p_crit) ^ 2 / ((m : ℝ) * p_crit ^ 3) ≤
      (8 / c₁ ^ 3) * (m : ℝ) ^ (-(8 / 3 : ℝ)) := by
    have hden : (m : ℝ) * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (m : ℝ) * p_crit ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpc_lo 3) hm0.le
    have hstep := div_le_div₀ zero_le_one hdiff_sq (by positivity) hden
    have heq : 1 / ((m : ℝ) * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 3) =
        (8 / c₁ ^ 3) * (m : ℝ) ^ (-(3 : ℝ)) := by
      rw [show (m : ℝ) * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
        (c₁ ^ 3 / 8) * (m : ℝ) ^ (3 : ℝ) by rw [rpow_three_eq hm0]; ring,
        Real.rpow_neg hm0.le]
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 3).ne']
    exact hstep.trans (heq ▸ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) (by positivity))
  have h3 : ((p_ref : ℝ) - p_crit) ^ 2 / (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (-(8 / 3 : ℝ)) := by
    have hstep : ((p_ref : ℝ) - p_crit) ^ 2 / (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (-(3 : ℝ)) := by
      refine (div_le_div₀ zero_le_one hdiff_sq (pow_pos hm0 3) le_rfl).trans_eq ?_
      rw [Real.rpow_neg hm0.le, ← Real.rpow_natCast (m : ℝ) 3, one_div]
      norm_cast
    exact hstep.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hcomb : 60 * N * (((p_ref : ℝ) - p_crit) ^ 2 / p_crit ^ 4) +
      (4 * N + 8 * (n : ℝ)) * (((p_ref : ℝ) - p_crit) ^ 2 / ((m : ℝ) * p_crit ^ 3)) +
      (16 * N + 32 * (n : ℝ) + 16) * (((p_ref : ℝ) - p_crit) ^ 2 / (m : ℝ) ^ 3) ≤
      (60 * N * (16 / c₁ ^ 4) + (4 * N + 8 * (n : ℝ)) * (8 / c₁ ^ 3) +
        (16 * N + 32 * (n : ℝ) + 16)) * (m : ℝ) ^ (-(8 / 3 : ℝ)) := by
    nlinarith [hN, hnR]
  refine hquad.trans ((mul_le_mul_of_nonneg_left hcomb (pow_nonneg hσ.le 4)).trans_eq ?_)
  dsimp only [C_diff, N]; ring

private lemma leading_at_crit_le_inv_m {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {m : ℕ} (hm1 : 1 ≤ (m : ℝ))
    (hmp_crit : (m : ℝ) / 2 ≤ (m : ℝ) - criticalPointLeadingNat hn hσ m)
    (hm8 : criticalPointLeadingNat hn hσ m ≤ (m : ℝ) / 8)
    (hpc_lo : (optimalSplitCoeff1 n / 2) * (m : ℝ) ^ (2 / 3 : ℝ) ≤
      criticalPointLeadingNat hn hσ m) :
    let c₁ := optimalSplitCoeff1 n
    let N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
    integrityMetricLeading n σ (m : ℝ) (criticalPointLeadingNat hn hσ m) ≤
      σ ^ 4 * (4 * N / (c₁ / 2) ^ 2 + 16 * N / (c₁ / 2) ^ 2 + 8 * (n : ℝ) / (c₁ / 2)) *
        (m : ℝ) ^ (-(4 / 3 : ℝ)) + (16 / 7 : ℝ) * σ ^ 4 / (m : ℝ) := by
  intro c₁ N
  have hc₁ : 0 < c₁ := optimalSplitCoeff1_pos' hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hN : 0 < N := by dsimp only [N]; positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  set p_crit := criticalPointLeadingNat hn hσ m
  rw [integrityMetricLeading_def]
  have ha : N / p_crit ^ 2 ≤ (4 * N / (c₁ / 2) ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
    have hden : ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤ p_crit ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpc_lo 2
    have hstep := div_le_div_of_nonneg_left hN.le (by positivity) hden
    have heq : N / ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 =
        (N / (c₁ / 2) ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
      rw [mul_pow, ← rpow_four_thirds_eq_sq hm0.le, Real.rpow_neg hm0.le]; ring
    have hle : N / (c₁ / 2) ^ 2 ≤ 4 * N / (c₁ / 2) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact hstep.trans (heq ▸ mul_le_mul_of_nonneg_right hle (by positivity))
  have hb : 2 * (n : ℝ) * ((n : ℝ) + 2) / (((m : ℝ) - p_crit) * p_crit ^ 2) ≤
      (16 * N / (c₁ / 2) ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
    have hden : ((m : ℝ) / 2) * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤
        ((m : ℝ) - p_crit) * p_crit ^ 2 :=
      mul_le_mul hmp_crit (pow_le_pow_left₀ (by positivity) hpc_lo 2) (by positivity) (by linarith)
    have hstep := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) + 2)) (by positivity) hden
    have heq : 2 * (n : ℝ) * ((n : ℝ) + 2) /
        (((m : ℝ) / 2) * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2) =
        (4 * N / (c₁ / 2) ^ 2) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
      rw [show ((m : ℝ) / 2) * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 =
        ((c₁ / 2) ^ 2 / 2) * (m : ℝ) ^ (7 / 3 : ℝ) by rw [rpow_seven_thirds_eq hm0]; ring,
        Real.rpow_neg hm0.le]
      dsimp only [N]; ring
    have hle : 4 * N / (c₁ / 2) ^ 2 ≤ 16 * N / (c₁ / 2) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact hstep.trans (heq ▸ mul_le_mul hle
      (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) (by positivity) (by positivity))
  have hc : 4 * (n : ℝ) / (((m : ℝ) - p_crit) * p_crit) ≤
      (8 * (n : ℝ) / (c₁ / 2)) * (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
    have hden : ((m : ℝ) / 2) * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) ≤ ((m : ℝ) - p_crit) * p_crit :=
      mul_le_mul hmp_crit hpc_lo (by positivity) (by linarith)
    have hstep := div_le_div_of_nonneg_left (mul_nonneg zero_le_four hnR.le) (by positivity) hden
    have heq : 4 * (n : ℝ) / (((m : ℝ) / 2) * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ))) =
        (8 * (n : ℝ) / (c₁ / 2)) * (m : ℝ) ^ (-(5 / 3 : ℝ)) := by
      rw [show ((m : ℝ) / 2) * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) =
        ((c₁ / 2) / 2) * (m : ℝ) ^ (5 / 3 : ℝ) by rw [rpow_five_thirds_eq hm0]; ring,
        Real.rpow_neg hm0.le]
      ring
    exact hstep.trans (heq ▸ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) (by positivity))
  have hd : 2 / ((m : ℝ) - p_crit) ≤ (16 / 7 : ℝ) / (m : ℝ) := by
    refine (div_le_div_of_nonneg_left zero_le_two (by linarith : (0 : ℝ) < (m : ℝ) * (7 / 8))
      (by linarith : (m : ℝ) * (7 / 8) ≤ (m : ℝ) - p_crit)).trans_eq ?_
    field_simp [hm0.ne']
    norm_num
  have hsum : (n : ℝ) * ((n : ℝ) + 2) / p_crit ^ 2 +
      2 * (n : ℝ) * ((n : ℝ) + 2) / (((m : ℝ) - p_crit) * p_crit ^ 2) +
      4 * (n : ℝ) / (((m : ℝ) - p_crit) * p_crit) + 2 / ((m : ℝ) - p_crit) ≤
      (4 * N / (c₁ / 2) ^ 2 + 16 * N / (c₁ / 2) ^ 2 + 8 * (n : ℝ) / (c₁ / 2)) *
        (m : ℝ) ^ (-(4 / 3 : ℝ)) + (16 / 7 : ℝ) / (m : ℝ) := by
    dsimp only [N] at ha hb ⊢
    calc (n : ℝ) * ((n : ℝ) + 2) / p_crit ^ 2 +
          2 * (n : ℝ) * ((n : ℝ) + 2) / (((m : ℝ) - p_crit) * p_crit ^ 2) +
          4 * (n : ℝ) / (((m : ℝ) - p_crit) * p_crit) + 2 / ((m : ℝ) - p_crit)
        ≤ (4 * ((n : ℝ) * ((n : ℝ) + 2)) / (c₁ / 2) ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) +
          (16 * ((n : ℝ) * ((n : ℝ) + 2)) / (c₁ / 2) ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) +
          (8 * (n : ℝ) / (c₁ / 2)) * (m : ℝ) ^ (-(4 / 3 : ℝ)) + (16 / 7 : ℝ) / (m : ℝ) :=
            add_le_add (add_le_add (add_le_add ha hb) hc) hd
      _ = (4 * ((n : ℝ) * ((n : ℝ) + 2)) / (c₁ / 2) ^ 2 +
          16 * ((n : ℝ) * ((n : ℝ) + 2)) / (c₁ / 2) ^ 2 +
          8 * (n : ℝ) / (c₁ / 2)) * (m : ℝ) ^ (-(4 / 3 : ℝ)) + (16 / 7 : ℝ) / (m : ℝ) := by
            ring
  refine (mul_le_mul_of_nonneg_left hsum (pow_nonneg hσ.le 4)).trans_eq ?_
  ring

private lemma eventual_ref_diff_and_error_bounds {n : ℕ} (hn : 0 < n) {S : Matrix (Fin n) (Fin n) ℝ}
    {α : ℝ} (c : ℝ) {σ : ℝ} (hσ : 0 < σ) (P₁ : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ p q : ℕ, P₁ ≤ p → p ≤ q →
      |integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q -
        integrityMetricThirdOrderCoeff n S α c σ / (p : ℝ) ^ 3| ≤
        K * (((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + ((q : ℝ) * (p : ℝ) ^ 2)⁻¹)) :
    let p_crit (m : ℕ) := criticalPointLeadingNat hn hσ m
    let p_ref (m : ℕ) := Nat.floor (p_crit m)
    ∃ (C_diff C_E : ℝ), 0 ≤ C_diff ∧ 0 ≤ C_E ∧
      ∀ᶠ m : ℕ in atTop,
        integrityMetricLeading n σ (m : ℝ) (p_ref m : ℝ) -
          integrityMetricLeading n σ (m : ℝ) (p_crit m) ≤
            C_diff * (m : ℝ) ^ (-(8 / 3 : ℝ)) ∧
        |integrityMetric (p_ref m) (m - p_ref m) S α c σ -
          integrityMetricLeadingPQ n σ (p_ref m) (m - p_ref m) -
          integrityMetricThirdOrderCoeff n S α c σ / (p_ref m : ℝ) ^ 3| ≤
            C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) ∧
        integrityMetric (p_ref m) (m - p_ref m) S α c σ ≤ 3 * σ ^ 4 / (m : ℝ) := by
  intro p_crit p_ref
  set c₁ := optimalSplitCoeff1 n
  have hc₁ : 0 < c₁ := optimalSplitCoeff1_pos' hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
  have hN : 0 < N := by dsimp only [N]; positivity
  set C_diff : ℝ := σ ^ 4 * (60 * N * (16 / c₁ ^ 4) +
    (4 * N + 8 * (n : ℝ)) * (8 / c₁ ^ 3) + (16 * N + 32 * (n : ℝ) + 16))
  set C_E : ℝ := K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2)
  set C₃ := integrityMetricThirdOrderCoeff n S α c σ
  set C_rem : ℝ := σ ^ 4 * (4 * N / (c₁ / 2) ^ 2 + 16 * N / (c₁ / 2) ^ 2 +
    8 * (n : ℝ) / (c₁ / 2)) + C_diff + |C₃| / (c₁ / 4) ^ 3 + C_E
  have hlim_rem : Tendsto (fun m : ℕ ↦ C_rem * (m : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < 1 / 3))
  have hev_rem : ∀ᶠ m : ℕ in atTop, C_rem * (m : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (5 / 7 : ℝ) * σ ^ 4 :=
    hlim_rem.eventually (eventually_le_nhds (by positivity))
  refine ⟨C_diff, C_E, by positivity, by positivity, ?_⟩
  filter_upwards [eventual_ref_point_properties hn hσ P₁, hev_rem] with m hp hrem
  rcases hp with ⟨hm1, href_geP, href_2m, habs, href_c4, _, href_half, href_2pc,
    hmp_ref, hmp_crit, hm8, hpc_lo, _⟩
  have href_geP' : P₁ + 1 ≤ p_ref m := href_geP
  have href_2m' : 2 * p_ref m ≤ m := href_2m
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have href_pos : 0 < (p_ref m : ℝ) :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hm0 _)) href_c4
  have href_mem : (p_ref m : ℝ) ∈ Ioo (0 : ℝ) (m : ℝ) := ⟨href_pos, by linarith⟩
  have hdiff_bound := ref_leading_diff_le_rpow_neg83 hn hσ hm1 href_mem habs href_half
    href_2pc hmp_ref hmp_crit hpc_lo
  have hE_raw := hbound (p_ref m) (m - p_ref m) (by omega) (by omega)
  have hq_cast : ((m - p_ref m : ℕ) : ℝ) = (m : ℝ) - (p_ref m : ℝ) := Nat.cast_sub (by omega)
  have hE_bound : |integrityMetric (p_ref m) (m - p_ref m) S α c σ -
      integrityMetricLeadingPQ n σ (p_ref m) (m - p_ref m) - C₃ / (p_ref m : ℝ) ^ 3| ≤
      C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
    have ht1 : ((p_ref m : ℝ) ^ (7 / 2 : ℝ))⁻¹ ≤
        (c₁ / 4) ^ (-(7 / 2 : ℝ)) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
      have hpow : ((c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ (7 / 2 : ℝ) ≤
          (p_ref m : ℝ) ^ (7 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) href_c4 (by norm_num)
      refine (inv_anti₀ (by positivity) hpow).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm0.le _), ← Real.rpow_mul hm0.le,
        mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hm0.le]
      norm_num
    have ht2 : (((m - p_ref m : ℕ) : ℝ) * (p_ref m : ℝ) ^ 2)⁻¹ ≤
        (32 / c₁ ^ 2) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
      rw [hq_cast]
      have hden : ((m : ℝ) / 2) * ((c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤
          ((m : ℝ) - (p_ref m : ℝ)) * (p_ref m : ℝ) ^ 2 :=
        mul_le_mul hmp_ref (pow_le_pow_left₀ (by positivity) href_c4 2) (by positivity)
          (by linarith)
      refine (inv_anti₀ (by positivity) hden).trans_eq ?_
      rw [show ((m : ℝ) / 2) * ((c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 =
        (c₁ ^ 2 / 32) * (m : ℝ) ^ (7 / 3 : ℝ) by rw [rpow_seven_thirds_eq hm0]; ring,
        Real.rpow_neg hm0.le]
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 (7 / 3)).ne']
    refine hE_raw.trans ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hK).trans_eq ?_)
    dsimp only [C_E]; ring
  refine ⟨hdiff_bound, hE_bound, ?_⟩
  have hfcrit := leading_at_crit_le_inv_m hn hσ hm1 hmp_crit hm8 hpc_lo
  have hpq_eq : integrityMetricLeadingPQ n σ (p_ref m) (m - p_ref m) =
      integrityMetricLeading n σ (m : ℝ) (p_ref m : ℝ) := by
    rw [integrityMetricLeadingPQ_def, hq_cast, add_sub_cancel]
  have hc3_ref : |C₃| / (p_ref m : ℝ) ^ 3 ≤ (|C₃| / (c₁ / 4) ^ 3) * (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
    have hden : ((c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (p_ref m : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) href_c4 3
    have hstep : |C₃| / (p_ref m : ℝ) ^ 3 ≤ (|C₃| / (c₁ / 4) ^ 3) * (m : ℝ) ^ (-(2 : ℝ)) := by
      refine (div_le_div_of_nonneg_left (abs_nonneg C₃) (by positivity) hden).trans_eq ?_
      rw [mul_pow, ← rpow_sq_eq_pow6 hm0.le, Real.rpow_neg hm0.le]
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 2).ne']
    exact hstep.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) (by positivity))
  have hdiff_43 : C_diff * (m : ℝ) ^ (-(8 / 3 : ℝ)) ≤ C_diff * (m : ℝ) ^ (-(4 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) (by positivity)
  have hE_43 : C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) ≤ C_E * (m : ℝ) ^ (-(4 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) (by positivity)
  have hrem_div : C_rem * (m : ℝ) ^ (-(4 / 3 : ℝ)) ≤ ((5 / 7 : ℝ) * σ ^ 4) / (m : ℝ) := by
    have heq : C_rem * (m : ℝ) ^ (-(4 / 3 : ℝ)) = (C_rem * (m : ℝ) ^ (-(1 / 3 : ℝ))) / (m : ℝ) := by
      rw [show -(4 / 3 : ℝ) = -(1 / 3 : ℝ) + -1 by norm_num, Real.rpow_add hm0,
        Real.rpow_neg_one]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hrem hm0.le
  have habs_tri := (abs_le.1 hE_bound).2
  rw [hpq_eq] at habs_tri
  have hc3_tri : C₃ / (p_ref m : ℝ) ^ 3 ≤ |C₃| / (p_ref m : ℝ) ^ 3 :=
    div_le_div_of_nonneg_right (le_abs_self C₃) (pow_nonneg href_pos.le 3)
  have hCrem_eq : σ ^ 4 * (4 * N / (c₁ / 2) ^ 2 + 16 * N / (c₁ / 2) ^ 2 +
      8 * (n : ℝ) / (c₁ / 2)) * (m : ℝ) ^ (-(4 / 3 : ℝ)) +
      C_diff * (m : ℝ) ^ (-(4 / 3 : ℝ)) + (|C₃| / (c₁ / 4) ^ 3) * (m : ℝ) ^ (-(4 / 3 : ℝ)) +
      C_E * (m : ℝ) ^ (-(4 / 3 : ℝ)) = C_rem * (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
    dsimp only [C_rem]; ring
  have hIM_le : integrityMetric (p_ref m) (m - p_ref m) S α c σ ≤
      C_rem * (m : ℝ) ^ (-(4 / 3 : ℝ)) + (16 / 7 : ℝ) * σ ^ 4 / (m : ℝ) := by
    dsimp only [N] at hfcrit hCrem_eq
    linarith
  have h21_7 : ((5 / 7 : ℝ) * σ ^ 4) / (m : ℝ) + (16 / 7 : ℝ) * σ ^ 4 / (m : ℝ) =
      3 * σ ^ 4 / (m : ℝ) := by ring
  linarith

private lemma inv_cube_sub_bound {a b c₁ m : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hc₁ : 0 < c₁)
    (hm0 : 0 < m) (ha_lo : (c₁ / 4) * m ^ (2 / 3 : ℝ) ≤ a)
    (hb_lo : (c₁ / 4) * m ^ (2 / 3 : ℝ) ≤ b)
    {M : ℝ} (hM : 0 < M) (ha_hi : a ≤ M * c₁ * m ^ (2 / 3 : ℝ))
    (hb_hi : b ≤ M * c₁ * m ^ (2 / 3 : ℝ)) :
    |a⁻¹ ^ 3 - b⁻¹ ^ 3| ≤ (3 * M ^ 2 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |b - a| * m ^ (-(8 / 3 : ℝ)) := by
  have hid : a⁻¹ ^ 3 - b⁻¹ ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) / (b ^ 3 * a ^ 3) := by
    field_simp [ha0.ne', hb0.ne']
    ring
  rw [hid, abs_div, abs_mul, abs_of_pos (by positivity : 0 < b ^ 2 + b * a + a ^ 2),
    abs_of_pos (by positivity : 0 < b ^ 3 * a ^ 3)]
  have hnum : b ^ 2 + b * a + a ^ 2 ≤ 3 * M ^ 2 * c₁ ^ 2 * m ^ (4 / 3 : ℝ) := by
    have h1 : b ^ 2 ≤ M ^ 2 * c₁ ^ 2 * m ^ (4 / 3 : ℝ) := by
      calc b ^ 2 ≤ (M * c₁ * m ^ (2 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ hb0.le hb_hi 2
        _ = M ^ 2 * c₁ ^ 2 * m ^ (4 / 3 : ℝ) := by
            rw [mul_pow, ← rpow_four_thirds_eq_sq hm0.le]; ring
    have h2 : a ^ 2 ≤ M ^ 2 * c₁ ^ 2 * m ^ (4 / 3 : ℝ) := by
      calc a ^ 2 ≤ (M * c₁ * m ^ (2 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ ha0.le ha_hi 2
        _ = M ^ 2 * c₁ ^ 2 * m ^ (4 / 3 : ℝ) := by
            rw [mul_pow, ← rpow_four_thirds_eq_sq hm0.le]; ring
    have h3 : b * a ≤ M ^ 2 * c₁ ^ 2 * m ^ (4 / 3 : ℝ) := by
      calc b * a ≤ (M * c₁ * m ^ (2 / 3 : ℝ)) * (M * c₁ * m ^ (2 / 3 : ℝ)) :=
            mul_le_mul hb_hi ha_hi ha0.le (by positivity)
        _ = M ^ 2 * c₁ ^ 2 * m ^ (4 / 3 : ℝ) := by
            rw [show (M * c₁ * m ^ (2 / 3 : ℝ)) * (M * c₁ * m ^ (2 / 3 : ℝ)) =
              M ^ 2 * c₁ ^ 2 * (m ^ (2 / 3 : ℝ)) ^ 2 by ring, ← rpow_four_thirds_eq_sq hm0.le]
    linarith
  have hden : (c₁ / 4) ^ 6 * m ^ (4 : ℝ) ≤ b ^ 3 * a ^ 3 := by
    have h1 : ((c₁ / 4) * m ^ (2 / 3 : ℝ)) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by positivity) hb_lo 3
    have h2 : ((c₁ / 4) * m ^ (2 / 3 : ℝ)) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by positivity) ha_lo 3
    calc (c₁ / 4) ^ 6 * m ^ (4 : ℝ)
        = ((c₁ / 4) * m ^ (2 / 3 : ℝ)) ^ 3 * ((c₁ / 4) * m ^ (2 / 3 : ℝ)) ^ 3 := by
            rw [mul_pow, rpow_pow4_eq_pow6 hm0.le]; ring
      _ ≤ b ^ 3 * a ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hexp : m ^ (-(8 / 3 : ℝ)) = m ^ (4 / 3 : ℝ) / m ^ (4 : ℝ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hm0 4).ne', ← Real.rpow_add hm0]; norm_num
  calc |b - a| * (b ^ 2 + b * a + a ^ 2) / (b ^ 3 * a ^ 3)
      ≤ |b - a| * (3 * M ^ 2 * c₁ ^ 2 * m ^ (4 / 3 : ℝ)) / ((c₁ / 4) ^ 6 * m ^ (4 : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (abs_nonneg _))
            (by positivity) hden
    _ = (3 * M ^ 2 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |b - a| * m ^ (-(8 / 3 : ℝ)) := by
          rw [hexp]; ring

private lemma quad_rpow_bound_to_rpow_one_sixth {u m B₁ B₂ : ℝ} (hm1 : 1 ≤ m)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hquad : u ^ 2 ≤ B₁ * |u| + B₂ * m ^ (1 / 3 : ℝ)) :
    |u| ≤ (B₁ + Real.sqrt B₂ + 1) * m ^ (1 / 6 : ℝ) := by
  have hm0 : 0 < m := by linarith
  set s := m ^ (1 / 6 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hm0 _
  have hs_ge1 : 1 ≤ s := Real.one_le_rpow hm1 (by norm_num)
  have hs_sq : s ^ 2 = m ^ (1 / 3 : ℝ) := by
    dsimp only [s]; rw [← Real.rpow_natCast (m ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hm0.le]; norm_num
  rw [← sq_abs u, ← hs_sq] at hquad
  by_contra hgt; push Not at hgt
  have hu_pos : 0 < |u| := lt_trans (mul_pos (by positivity) hs_pos) hgt
  have hsqrt_sq : Real.sqrt B₂ ^ 2 = B₂ := Real.sq_sqrt hB₂
  have h1 : B₁ * |u| ≤ B₁ * s * |u| := by
    calc B₁ * |u| = B₁ * 1 * |u| := by ring
      _ ≤ B₁ * s * |u| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_ge1 hB₁) hu_pos.le
  have h2 : Real.sqrt B₂ * s < |u| := by nlinarith [Real.sqrt_nonneg B₂]
  have h3 : B₂ * s ^ 2 ≤ (Real.sqrt B₂ * s) * |u| := by
    have : B₂ * s ^ 2 = (Real.sqrt B₂ * s) * (Real.sqrt B₂ * s) := by
      calc B₂ * s ^ 2 = Real.sqrt B₂ ^ 2 * s ^ 2 := by rw [hsqrt_sq]
        _ = (Real.sqrt B₂ * s) * (Real.sqrt B₂ * s) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2.le (mul_nonneg (Real.sqrt_nonneg B₂) hs_pos.le)
  have h4 : (B₁ * s + Real.sqrt B₂ * s) * |u| < |u| * |u| := by
    have : B₁ * s + Real.sqrt B₂ * s < |u| := by linarith
    exact mul_lt_mul_of_pos_right this hu_pos
  have h5 : (B₁ * s + Real.sqrt B₂ * s) * |u| = B₁ * s * |u| + (Real.sqrt B₂ * s) * |u| := by ring
  linarith [sq |u|]

private lemma isBigO_Ico_minimizer_sub_optimalTrainingSize {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {p_star : ℕ → ℕ}
    (hp_min : ∀ᶠ m : ℕ in atTop, ∃ hp_lt : p_star m < m, k ≤ p_star m ∧
      ∀ p : ℕ, ∀ hp : p < m, k ≤ p →
        jointIntegrityMetric m (p_star m) (le_of_lt hp_lt) S α c σ ≤
          jointIntegrityMetric m p (le_of_lt hp) S α c σ) :
    (fun m : ℕ ↦ (p_star m : ℝ) - optimalTrainingSize n (m : ℝ))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (1 / 6 : ℝ)) := by
  set c₁ := optimalSplitCoeff1 n
  have hc₁ : 0 < c₁ := optimalSplitCoeff1_pos' hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set N : ℝ := (n : ℝ) * ((n : ℝ) + 2)
  have hN : 0 < N := by dsimp only [N]; positivity
  obtain ⟨P₁, K, _, _, hK, hbound1⟩ := exists_uniform_leading_quad_bound hn hS hα c hσ
  obtain ⟨δ₁, hδ₁, hlow⟩ := exists_pos_lower_bound_integrityMetric_le hn P₁ hS (c := c) hα hσ
  obtain ⟨C_diff, C_E, hC_diff, hC_E, href_bounds⟩ :=
    eventual_ref_diff_and_error_bounds hn c hσ P₁ K hK fun p q hp hpq ↦
      (hbound1 p q hp hpq).2
  let p_crit : ℕ → ℝ := fun m ↦ criticalPointLeadingNat hn hσ m
  let p_ref : ℕ → ℕ := fun m ↦ Nat.floor (p_crit m)
  set C₃ := integrityMetricThirdOrderCoeff n S α c σ
  have hev_δ₁ : ∀ᶠ m : ℕ in atTop, 3 * σ ^ 4 / (m : ℝ) < δ₁ :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (eventually_lt_nhds hδ₁)
  set C_small : ℝ := C_diff + |C₃| / (c₁ / 4) ^ 3 + C_E
  have hev_small : ∀ᶠ m : ℕ in atTop,
      C_small * (m : ℝ) ^ (-(2 / 3 : ℝ)) < σ ^ 4 * N / (8 * c₁ ^ 2) := by
    have hlim : Tendsto (fun m : ℕ ↦ C_small * (m : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < 2 / 3))
    exact hlim.eventually (eventually_lt_nhds (by positivity))
  set C_large : ℝ := C_diff + |C₃| / c₁ ^ 3 + |C₃| / (c₁ / 4) ^ 3 +
    K * (c₁ ^ (-(7 / 2 : ℝ)) + 2 / c₁ ^ 2) + C_E
  have hev_large : ∀ᶠ m : ℕ in atTop,
      C_large * (m : ℝ) ^ (-(2 / 3 : ℝ)) < σ ^ 4 * N / (4 * c₁ ^ 2) := by
    have hlim : Tendsto (fun m : ℕ ↦ C_large * (m : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < 2 / 3))
    exact hlim.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨C_crit, hC_crit⟩ := Asymptotics.isBigO_iff.1
    (isBigO_criticalPointLeading_sub_optimalTrainingSize n hn hσ)
  set A₀ : ℝ := σ ^ 4 * N / (32 * c₁ ^ 4)
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  set B₁ : ℝ := (|C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6)) / A₀
  set B₂ : ℝ := (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) +
    K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) + C_E) / A₀
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨B₁ + Real.sqrt B₂ + 1 + max C_crit 0, ?_⟩
  filter_upwards [hp_min, eventual_ref_point_properties hn hσ (max P₁ k),
    href_bounds, hev_δ₁, hev_small, hev_large, hC_crit] with
    m ⟨hp_lt, hp_gek, hmin⟩ href_prop href_bd hδ_lt hsmall_lt hlarge_lt hcrit_bd
  rcases href_prop with ⟨hm1, href_ge_max, href_2m, habs_rb, href_c4, href_c2,
    _, _, _, _, _, hpc_lo, hpc_hi⟩
  have href_ge_max' : max P₁ k ≤ p_ref m := Nat.le_of_succ_le href_ge_max
  have href_2m' : 2 * p_ref m ≤ m := href_2m
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hrpos : 0 < (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm0 _
  have href_lt : p_ref m < m := by omega
  have hp_pos1 : 1 ≤ p_star m := le_trans hk hp_gek
  have hIM_le : integrityMetric (p_star m) (m - p_star m) S α c σ ≤
      integrityMetric (p_ref m) (m - p_ref m) S α c σ := by
    have h1 := hmin (p_ref m) href_lt (by omega)
    rw [jointIntegrityMetric_eq_integrityMetric (by omega) hp_lt hS.posSemidef hα c σ,
      jointIntegrityMetric_eq_integrityMetric (by omega) href_lt hS.posSemidef hα c σ] at h1
    exact h1
  have hp_gt_P1 : P₁ < p_star m := by
    by_contra hle; push Not at hle
    have h1 := hlow (p_star m) (m - p_star m) hp_pos1 hle (by omega)
    exact lt_irrefl _ (lt_of_le_of_lt (h1.trans (hIM_le.trans href_bd.2.2)) hδ_lt)
  have hp_le_half : p_star m ≤ m / 2 := by
    by_contra hgt; push Not at hgt
    have hq_pos : 0 < m - p_star m := by omega
    have hq_lt : ((m - p_star m : ℕ) : ℝ) < (m : ℝ) / 2 := by
      rw [Nat.cast_sub (le_of_lt hp_lt)]
      have : (m : ℝ) < 2 * (p_star m : ℝ) := by exact_mod_cast (show m < 2 * p_star m by omega)
      linarith
    have hlow_q := two_mul_pow_four_div_le_integrityMetric hS.posSemidef hα hp_pos1 hq_pos c σ
    have h1 : 4 * σ ^ 4 / (m : ℝ) < 2 * σ ^ 4 / ((m - p_star m : ℕ) : ℝ) := by
      have hdiv := div_lt_div_of_pos_left (by positivity : 0 < 2 * σ ^ 4)
        (Nat.cast_pos.2 hq_pos) hq_lt
      have heq : 4 * σ ^ 4 / (m : ℝ) = 2 * σ ^ 4 / ((m : ℝ) / 2) := by ring
      exact heq ▸ hdiv
    have h2 : 3 * σ ^ 4 / (m : ℝ) < 4 * σ ^ 4 / (m : ℝ) :=
      div_lt_div_of_pos_right (by linarith [pow_pos hσ 4]) hm0
    exact lt_irrefl _ (lt_of_lt_of_le (h2.trans (h1.trans_le hlow_q)) (hIM_le.trans href_bd.2.2))
  have hp_q_cast : ((m - p_star m : ℕ) : ℝ) = (m : ℝ) - (p_star m : ℝ) :=
    Nat.cast_sub (le_of_lt hp_lt)
  have href_q_cast : ((m - p_ref m : ℕ) : ℝ) = (m : ℝ) - (p_ref m : ℝ) :=
    Nat.cast_sub (le_of_lt href_lt)
  have hp_posR : (0 : ℝ) < (p_star m : ℝ) := Nat.cast_pos.2 hp_pos1
  have href_posR : (0 : ℝ) < (p_ref m : ℝ) := Nat.cast_pos.2 (by omega)
  have hpc_posR : 0 < p_crit m := lt_of_lt_of_le (mul_pos (half_pos hc₁) hrpos) hpc_lo
  have hp_mem_Ioo : (p_star m : ℝ) ∈ Ioo (0 : ℝ) (m : ℝ) := ⟨hp_posR, Nat.cast_lt.2 hp_lt⟩
  have hpc_eq : p_crit m = criticalPointLeading hn hσ hm0 :=
    criticalPointLeadingNat_pos hn hσ (by exact_mod_cast hm0)
  have hE_star := (hbound1 (p_star m) (m - p_star m) (by omega) (by omega)).2
  have hquad_star := (hbound1 (p_star m) (m - p_star m) (by omega) (by omega)).1
  have hstep8 :
      integrityMetricLeading n σ (m : ℝ) (p_star m : ℝ) -
        integrityMetricLeading n σ (m : ℝ) (p_crit m) ≤
      (integrityMetricLeading n σ (m : ℝ) (p_ref m : ℝ) -
        integrityMetricLeading n σ (m : ℝ) (p_crit m)) +
      C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) +
      K * (((p_star m : ℝ) ^ (7 / 2 : ℝ))⁻¹ + (((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2)⁻¹) +
      C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
    have hs_lo := (abs_le.1 hE_star).1
    have hr_hi : integrityMetric (p_ref m) (m - p_ref m) S α c σ -
        integrityMetricLeadingPQ n σ (p_ref m) (m - p_ref m) - C₃ / (p_ref m : ℝ) ^ 3 ≤
        C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) := (abs_le.1 href_bd.2.1).2
    rw [integrityMetricLeadingPQ_def, hp_q_cast, add_sub_cancel, ← hp_q_cast] at hs_lo
    rw [integrityMetricLeadingPQ_def, href_q_cast, add_sub_cancel] at hr_hi
    have hinv3 : C₃ / (p_ref m : ℝ) ^ 3 - C₃ / (p_star m : ℝ) ^ 3 =
        C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow, inv_pow]; ring
    linarith [hs_lo, hr_hi, hIM_le, hinv3]
  have hc3_ref_2 : |C₃| / (p_ref m : ℝ) ^ 3 ≤
      (|C₃| / (c₁ / 4) ^ 3) * (m : ℝ) ^ (-(2 : ℝ)) := by
    have hden : ((c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (p_ref m : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) href_c4 3
    refine (div_le_div_of_nonneg_left (abs_nonneg C₃) (by positivity) hden).trans_eq ?_
    rw [mul_pow, ← rpow_sq_eq_pow6 hm0.le, Real.rpow_neg hm0.le]
    field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 2).ne']
  have hdiff_2 : C_diff * (m : ℝ) ^ (-(8 / 3 : ℝ)) ≤ C_diff * (m : ℝ) ^ (-(2 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) hC_diff
  have hE_2 : C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) ≤ C_E * (m : ℝ) ^ (-(2 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) hC_E
  have hp_gt_half : p_crit m / 2 < (p_star m : ℝ) := by
    by_contra hle; push Not at hle
    have hlow_half := sub_criticalPointLeading_ge_of_le_half hn hσ hm0
      hp_mem_Ioo (hpc_eq ▸ hle)
    rw [← hpc_eq] at hlow_half
    have hquad_lo := (abs_le.1 hquad_star).1
    rw [integrityMetricLeadingPQ_def, hp_q_cast, add_sub_cancel] at hquad_lo
    have hr_hi := (abs_le.1 href_bd.2.1).2
    rw [integrityMetricLeadingPQ_def, href_q_cast, add_sub_cancel] at hr_hi
    have hc3_r : C₃ / (p_ref m : ℝ) ^ 3 ≤ |C₃| / (p_ref m : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (le_abs_self C₃) (pow_nonneg href_posR.le 3)
    have hstar_le_c1 : (p_star m : ℝ) ≤ c₁ * (m : ℝ) ^ (2 / 3 : ℝ) := by
      calc (p_star m : ℝ) ≤ p_crit m / 2 := hle
        _ ≤ (2 * c₁ * (m : ℝ) ^ (2 / 3 : ℝ)) / 2 := div_le_div_of_nonneg_right hpc_hi zero_le_two
        _ = c₁ * (m : ℝ) ^ (2 / 3 : ℝ) := by ring
    have hquarter : σ ^ 4 * N / (8 * c₁ ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) ≤
        σ ^ 4 * N / (8 * (p_star m : ℝ) ^ 2) := by
      have hp2 : 8 * (p_star m : ℝ) ^ 2 ≤ 8 * c₁ ^ 2 * (m : ℝ) ^ (4 / 3 : ℝ) := by
        calc 8 * (p_star m : ℝ) ^ 2 ≤ 8 * (c₁ * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp_posR.le hstar_le_c1 2) (by norm_num)
          _ = 8 * c₁ ^ 2 * (m : ℝ) ^ (4 / 3 : ℝ) := by
              rw [mul_pow, ← rpow_four_thirds_eq_sq hm0.le]; ring
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hp2).trans_eq' ?_
      rw [Real.rpow_neg hm0.le]
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 (4 / 3)).ne']
    have hstrict : C_small * (m : ℝ) ^ (-(2 : ℝ)) <
        σ ^ 4 * N / (8 * c₁ ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_right hsmall_lt (Real.rpow_pos_of_pos hm0 (-(4 / 3 : ℝ)))
      have hexp : (m : ℝ) ^ (-(2 / 3 : ℝ)) * (m : ℝ) ^ (-(4 / 3 : ℝ)) = (m : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hm0]; norm_num
      rwa [mul_assoc, hexp] at hmul
    have hchain1 : σ ^ 4 * N / (8 * c₁ ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) ≤
        integrityMetric (p_star m) (m - p_star m) S α c σ -
          integrityMetricLeading n σ (m : ℝ) (p_crit m) := by
      have hlow_half' : σ ^ 4 * N / (4 * (p_star m : ℝ) ^ 2) ≤
          integrityMetricLeading n σ (m : ℝ) (p_star m : ℝ) -
            integrityMetricLeading n σ (m : ℝ) (p_crit m) := hlow_half
      have hquad_lo' : -(σ ^ 4 * N / (8 * (p_star m : ℝ) ^ 2)) ≤
          integrityMetric (p_star m) (m - p_star m) S α c σ -
            integrityMetricLeading n σ (m : ℝ) (p_star m : ℝ) := hquad_lo
      have hsum := add_le_add hlow_half' hquad_lo'
      have hl : σ ^ 4 * N / (8 * (p_star m : ℝ) ^ 2) =
          σ ^ 4 * N / (4 * (p_star m : ℝ) ^ 2) + -(σ ^ 4 * N / (8 * (p_star m : ℝ) ^ 2)) := by
        ring
      have hr : (integrityMetricLeading n σ (m : ℝ) (p_star m : ℝ) -
            integrityMetricLeading n σ (m : ℝ) (p_crit m)) +
          (integrityMetric (p_star m) (m - p_star m) S α c σ -
            integrityMetricLeading n σ (m : ℝ) (p_star m : ℝ)) =
          integrityMetric (p_star m) (m - p_star m) S α c σ -
            integrityMetricLeading n σ (m : ℝ) (p_crit m) := by
        ring
      exact hquarter.trans (by rw [hl, ← hr]; exact hsum)
    have hchain2 : integrityMetric (p_ref m) (m - p_ref m) S α c σ -
        integrityMetricLeading n σ (m : ℝ) (p_crit m) ≤
        C_small * (m : ℝ) ^ (-(2 : ℝ)) := by
      calc integrityMetric (p_ref m) (m - p_ref m) S α c σ -
            integrityMetricLeading n σ (m : ℝ) (p_crit m)
          = (integrityMetric (p_ref m) (m - p_ref m) S α c σ -
              integrityMetricLeading n σ (m : ℝ) (p_ref m : ℝ) - C₃ / (p_ref m : ℝ) ^ 3) +
            C₃ / (p_ref m : ℝ) ^ 3 +
            (integrityMetricLeading n σ (m : ℝ) (p_ref m : ℝ) -
              integrityMetricLeading n σ (m : ℝ) (p_crit m)) := by ring
        _ ≤ C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) + |C₃| / (p_ref m : ℝ) ^ 3 +
              C_diff * (m : ℝ) ^ (-(8 / 3 : ℝ)) :=
                add_le_add (add_le_add hr_hi hc3_r) href_bd.1
        _ ≤ C_E * (m : ℝ) ^ (-(2 : ℝ)) + (|C₃| / (c₁ / 4) ^ 3) * (m : ℝ) ^ (-(2 : ℝ)) +
              C_diff * (m : ℝ) ^ (-(2 : ℝ)) :=
                add_le_add (add_le_add hE_2 hc3_ref_2) hdiff_2
        _ = C_small * (m : ℝ) ^ (-(2 : ℝ)) := by dsimp only [C_small]; ring
    exact lt_irrefl _ (lt_of_le_of_lt
      (hchain1.trans (sub_le_sub_right hIM_le _)) (hchain2.trans_lt hstrict))
  have hp_lt_two : (p_star m : ℝ) < 2 * p_crit m := by
    by_contra hge; push Not at hge
    have hlow_two := sub_criticalPointLeading_ge_of_two_mul_le hn hσ hm0
      hp_mem_Ioo (hpc_eq ▸ hge)
    rw [← hpc_eq] at hlow_two
    have hp_ge_c1 : c₁ * (m : ℝ) ^ (2 / 3 : ℝ) ≤ (p_star m : ℝ) := by
      calc c₁ * (m : ℝ) ^ (2 / 3 : ℝ) = 2 * ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ 2 * p_crit m := mul_le_mul_of_nonneg_left hpc_lo zero_le_two
        _ ≤ (p_star m : ℝ) := hge
    have hmp_star : (m : ℝ) / 2 ≤ ((m - p_star m : ℕ) : ℝ) := by
      rw [hp_q_cast]
      have : 2 * (p_star m : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * p_star m ≤ m by omega)
      linarith
    have hE_star_2 : K * (((p_star m : ℝ) ^ (7 / 2 : ℝ))⁻¹ +
        (((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2)⁻¹) ≤
        K * (c₁ ^ (-(7 / 2 : ℝ)) + 2 / c₁ ^ 2) * (m : ℝ) ^ (-(2 : ℝ)) := by
      have ht1 : ((p_star m : ℝ) ^ (7 / 2 : ℝ))⁻¹ ≤
        c₁ ^ (-(7 / 2 : ℝ)) * (m : ℝ) ^ (-(2 : ℝ)) := by
        have hpow : (c₁ * (m : ℝ) ^ (2 / 3 : ℝ)) ^ (7 / 2 : ℝ) ≤ (p_star m : ℝ) ^ (7 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hp_ge_c1 (by norm_num)
        refine (inv_anti₀ (by positivity) hpow).trans ?_
        rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hm0.le _), ← Real.rpow_mul hm0.le,
          mul_inv, ← Real.rpow_neg hc₁.le, ← Real.rpow_neg hm0.le]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) (by positivity)
      have ht2 : (((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2)⁻¹ ≤
          (2 / c₁ ^ 2) * (m : ℝ) ^ (-(2 : ℝ)) := by
        have hden : ((m : ℝ) / 2) * (c₁ * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤
            ((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2 :=
          mul_le_mul hmp_star (pow_le_pow_left₀ (by positivity) hp_ge_c1 2)
            (by positivity) (by positivity)
        refine (inv_anti₀ (by positivity) hden).trans ?_
        rw [show ((m : ℝ) / 2) * (c₁ * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 =
          (c₁ ^ 2 / 2) * (m : ℝ) ^ (7 / 3 : ℝ) by rw [rpow_seven_thirds_eq hm0]; ring,
          mul_inv, ← Real.rpow_neg hm0.le]
        have heq : (c₁ ^ 2 / 2)⁻¹ = 2 / c₁ ^ 2 := by field_simp [hc₁.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)) (by positivity)
      calc K * (((p_star m : ℝ) ^ (7 / 2 : ℝ))⁻¹ +
            (((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2)⁻¹)
          ≤ K * (c₁ ^ (-(7 / 2 : ℝ)) * (m : ℝ) ^ (-(2 : ℝ)) +
            (2 / c₁ ^ 2) * (m : ℝ) ^ (-(2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hK
        _ = K * (c₁ ^ (-(7 / 2 : ℝ)) + 2 / c₁ ^ 2) * (m : ℝ) ^ (-(2 : ℝ)) := by ring
    have hc3_star : |C₃| / (p_star m : ℝ) ^ 3 ≤ (|C₃| / c₁ ^ 3) * (m : ℝ) ^ (-(2 : ℝ)) := by
      have hden : (c₁ * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (p_star m : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hp_ge_c1 3
      refine (div_le_div_of_nonneg_left (abs_nonneg C₃) (by positivity) hden).trans_eq ?_
      rw [mul_pow, ← rpow_sq_eq_pow6 hm0.le, Real.rpow_neg hm0.le]
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 2).ne']
    have hC3_diff : C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) ≤
        |C₃| / (p_ref m : ℝ) ^ 3 + |C₃| / (p_star m : ℝ) ^ 3 := by
      calc C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3)
          = C₃ / (p_ref m : ℝ) ^ 3 - C₃ / (p_star m : ℝ) ^ 3 := by
              rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow, inv_pow]; ring
        _ ≤ |C₃ / (p_ref m : ℝ) ^ 3 - C₃ / (p_star m : ℝ) ^ 3| := le_abs_self _
        _ ≤ |C₃ / (p_ref m : ℝ) ^ 3| + |C₃ / (p_star m : ℝ) ^ 3| := abs_sub _ _
        _ = |C₃| / (p_ref m : ℝ) ^ 3 + |C₃| / (p_star m : ℝ) ^ 3 := by
              rw [abs_div, abs_div, abs_of_pos (pow_pos href_posR 3),
                abs_of_pos (pow_pos hp_posR 3)]
    have hlhs_ge : σ ^ 4 * N / (4 * c₁ ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) ≤
        σ ^ 4 * N / (p_crit m) ^ 2 := by
      have hden : (p_crit m) ^ 2 ≤ 4 * c₁ ^ 2 * (m : ℝ) ^ (4 / 3 : ℝ) := by
        calc (p_crit m) ^ 2 ≤ (2 * c₁ * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hpc_posR.le hpc_hi 2
          _ = 4 * c₁ ^ 2 * (m : ℝ) ^ (4 / 3 : ℝ) := by
              rw [mul_pow, ← rpow_four_thirds_eq_sq hm0.le]; ring
      refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hpc_posR 2) hden).trans_eq' ?_
      rw [Real.rpow_neg hm0.le]
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 (4 / 3)).ne']
    have hstrict : C_large * (m : ℝ) ^ (-(2 : ℝ)) <
        σ ^ 4 * N / (4 * c₁ ^ 2) * (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_right hlarge_lt (Real.rpow_pos_of_pos hm0 (-(4 / 3 : ℝ)))
      have hexp : (m : ℝ) ^ (-(2 / 3 : ℝ)) * (m : ℝ) ^ (-(4 / 3 : ℝ)) = (m : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hm0]; norm_num
      rwa [mul_assoc, hexp] at hmul
    have hrhs_le : integrityMetricLeading n σ (m : ℝ) (p_star m : ℝ) -
        integrityMetricLeading n σ (m : ℝ) (p_crit m) ≤
        C_large * (m : ℝ) ^ (-(2 : ℝ)) := by
      have hc3_sum : C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) ≤
          (|C₃| / (c₁ / 4) ^ 3 + |C₃| / c₁ ^ 3) * (m : ℝ) ^ (-(2 : ℝ)) := by
        calc C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3)
            ≤ |C₃| / (p_ref m : ℝ) ^ 3 + |C₃| / (p_star m : ℝ) ^ 3 := hC3_diff
          _ ≤ (|C₃| / (c₁ / 4) ^ 3) * (m : ℝ) ^ (-(2 : ℝ)) +
                (|C₃| / c₁ ^ 3) * (m : ℝ) ^ (-(2 : ℝ)) := add_le_add hc3_ref_2 hc3_star
          _ = (|C₃| / (c₁ / 4) ^ 3 + |C₃| / c₁ ^ 3) * (m : ℝ) ^ (-(2 : ℝ)) := by ring
      calc integrityMetricLeading n σ (m : ℝ) (p_star m : ℝ) -
            integrityMetricLeading n σ (m : ℝ) (p_crit m)
          ≤ (integrityMetricLeading n σ (m : ℝ) (p_ref m : ℝ) -
              integrityMetricLeading n σ (m : ℝ) (p_crit m)) +
            C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) +
            K * (((p_star m : ℝ) ^ (7 / 2 : ℝ))⁻¹ +
              (((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2)⁻¹) +
            C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) := hstep8
        _ ≤ C_diff * (m : ℝ) ^ (-(2 : ℝ)) +
            (|C₃| / (c₁ / 4) ^ 3 + |C₃| / c₁ ^ 3) * (m : ℝ) ^ (-(2 : ℝ)) +
            K * (c₁ ^ (-(7 / 2 : ℝ)) + 2 / c₁ ^ 2) * (m : ℝ) ^ (-(2 : ℝ)) +
            C_E * (m : ℝ) ^ (-(2 : ℝ)) :=
              add_le_add (add_le_add (add_le_add (href_bd.1.trans hdiff_2) hc3_sum) hE_star_2)
                hE_2
        _ = C_large * (m : ℝ) ^ (-(2 : ℝ)) := by dsimp only [C_large]; ring
    exact lt_irrefl _ (lt_of_le_of_lt (hlhs_ge.trans hlow_two) (hrhs_le.trans_lt hstrict))
  -- Middle window `p_crit / 2 < p_star < 2 * p_crit`
  have hmid := sub_criticalPointLeading_ge_of_mem_Icc hn hσ hm0
    hp_mem_Ioo (hpc_eq ▸ hp_gt_half.le) (hpc_eq ▸ hp_lt_two.le)
  rw [← hpc_eq] at hmid
  have hp_lo_c4 : (c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ) ≤ (p_star m : ℝ) := by
    calc (c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ)
        = ((c₁ / 2) * (m : ℝ) ^ (2 / 3 : ℝ)) / 2 := by ring
      _ ≤ p_crit m / 2 := div_le_div_of_nonneg_right hpc_lo zero_le_two
      _ ≤ (p_star m : ℝ) := hp_gt_half.le
  have hp_hi_4c : (p_star m : ℝ) ≤ 4 * c₁ * (m : ℝ) ^ (2 / 3 : ℝ) := by
    calc (p_star m : ℝ) ≤ 2 * p_crit m := hp_lt_two.le
      _ ≤ 2 * (2 * c₁ * (m : ℝ) ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hpc_hi zero_le_two
      _ = 4 * c₁ * (m : ℝ) ^ (2 / 3 : ℝ) := by ring
  have hmp_star : (m : ℝ) / 2 ≤ ((m - p_star m : ℕ) : ℝ) := by
    rw [hp_q_cast]
    have : 2 * (p_star m : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * p_star m ≤ m by omega)
    linarith
  have hrb_bound : |(p_ref m : ℝ)⁻¹ ^ 3 - (p_crit m)⁻¹ ^ 3| ≤
      (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) * (m : ℝ) ^ (-(8 / 3 : ℝ)) := by
    have hraw := inv_cube_sub_bound href_posR hpc_posR hc₁ hm0 href_c4 (by linarith [hpc_lo])
      (by norm_num : (0 : ℝ) < 2) href_c2 hpc_hi
    have hnum1 : |p_crit m - (p_ref m : ℝ)| ≤ 1 := by rwa [abs_sub_comm]
    refine hraw.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hnum1
      (by positivity : 0 ≤ 3 * (2 : ℝ) ^ 2 * c₁ ^ 2 / (c₁ / 4) ^ 6)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hm0.le (-(8 / 3 : ℝ)))
    exact hmul2.trans_eq (by ring)
  have hab_bound : |(p_crit m)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3| ≤
      (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) - p_crit m| * (m : ℝ) ^ (-(8 / 3 : ℝ)) := by
    have hraw := inv_cube_sub_bound hpc_posR hp_posR hc₁ hm0 (by linarith [hpc_lo]) hp_lo_c4
      (by norm_num : (0 : ℝ) < 4) (by linarith [hpc_hi]) hp_hi_4c
    exact hraw.trans_eq (by ring)
  have hE_star_73 : K * (((p_star m : ℝ) ^ (7 / 2 : ℝ))⁻¹ +
      (((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2)⁻¹) ≤
      K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
    have ht1 : ((p_star m : ℝ) ^ (7 / 2 : ℝ))⁻¹ ≤
        (c₁ / 4) ^ (-(7 / 2 : ℝ)) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
      have hpow : ((c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ (7 / 2 : ℝ) ≤
          (p_star m : ℝ) ^ (7 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp_lo_c4 (by norm_num)
      refine (inv_anti₀ (by positivity) hpow).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm0.le _), ← Real.rpow_mul hm0.le,
        mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hm0.le]
      norm_num
    have ht2 : (((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2)⁻¹ ≤
        (32 / c₁ ^ 2) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
      have hden : ((m : ℝ) / 2) * ((c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤
          ((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2 :=
        mul_le_mul hmp_star (pow_le_pow_left₀ (by positivity) hp_lo_c4 2)
          (by positivity) (by positivity)
      refine (inv_anti₀ (by positivity) hden).trans_eq ?_
      rw [show ((m : ℝ) / 2) * ((c₁ / 4) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 2 =
        (c₁ ^ 2 / 32) * (m : ℝ) ^ (7 / 3 : ℝ) by rw [rpow_seven_thirds_eq hm0]; ring,
        Real.rpow_neg hm0.le]
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 (7 / 3)).ne']
    calc K * (((p_star m : ℝ) ^ (7 / 2 : ℝ))⁻¹ +
          (((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2)⁻¹)
        ≤ K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) * (m : ℝ) ^ (-(7 / 3 : ℝ)) +
            (32 / c₁ ^ 2) * (m : ℝ) ^ (-(7 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hK
      _ = K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by ring
  have hlhs_A0 : A₀ * (m : ℝ) ^ (-(8 / 3 : ℝ)) * ((p_star m : ℝ) - p_crit m) ^ 2 ≤
      σ ^ 4 * N / (2 * (p_crit m) ^ 4) * ((p_star m : ℝ) - p_crit m) ^ 2 := by
    have hden : 2 * (p_crit m) ^ 4 ≤ 32 * c₁ ^ 4 * (m : ℝ) ^ (8 / 3 : ℝ) := by
      calc 2 * (p_crit m) ^ 4 ≤ 2 * (2 * c₁ * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpc_posR.le hpc_hi 4) zero_le_two
        _ = 32 * c₁ ^ 4 * (m : ℝ) ^ (8 / 3 : ℝ) := by
            rw [mul_pow, ← rpow_eight_thirds_eq_pow4 hm0.le]; ring
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ σ ^ 4 * N)
      (by positivity : 0 < 2 * (p_crit m) ^ 4) hden
    have heq : σ ^ 4 * N / (32 * c₁ ^ 4 * (m : ℝ) ^ (8 / 3 : ℝ)) =
        A₀ * (m : ℝ) ^ (-(8 / 3 : ℝ)) := by
      dsimp only [A₀]; rw [Real.rpow_neg hm0.le]
      field_simp [hc₁.ne', (Real.rpow_pos_of_pos hm0 (8 / 3)).ne']
    rw [heq] at hdiv
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  have hC3_split : C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) ≤
      |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) * (m : ℝ) ^ (-(8 / 3 : ℝ)) +
      |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) - p_crit m| *
        (m : ℝ) ^ (-(8 / 3 : ℝ)) := by
    have h1 : C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) =
        C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_crit m)⁻¹ ^ 3) +
        C₃ * ((p_crit m)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) := by ring
    have h2 : C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_crit m)⁻¹ ^ 3) ≤
        |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) * (m : ℝ) ^ (-(8 / 3 : ℝ)) :=
      ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        ((mul_le_mul_of_nonneg_left hrb_bound (abs_nonneg C₃)).trans_eq (by ring))
    have h3 : C₃ * ((p_crit m)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) ≤
        |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) - p_crit m| *
          (m : ℝ) ^ (-(8 / 3 : ℝ)) :=
      ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        ((mul_le_mul_of_nonneg_left hab_bound (abs_nonneg C₃)).trans_eq (by ring))
    rw [h1]
    exact add_le_add h2 h3
  have hcomb : A₀ * (m : ℝ) ^ (-(8 / 3 : ℝ)) * ((p_star m : ℝ) - p_crit m) ^ 2 ≤
      |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) - p_crit m| * (m : ℝ) ^ (-(8 / 3 : ℝ)) +
      (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) +
        K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) + C_E) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
    have href_E : C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) ≤ C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) := le_rfl
    have h83_73 : (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6)) * (m : ℝ) ^ (-(8 / 3 : ℝ)) ≤
        (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6)) * (m : ℝ) ^ (-(7 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
        (by positivity)
    calc A₀ * (m : ℝ) ^ (-(8 / 3 : ℝ)) * ((p_star m : ℝ) - p_crit m) ^ 2
        ≤ σ ^ 4 * N / (2 * (p_crit m) ^ 4) * ((p_star m : ℝ) - p_crit m) ^ 2 := hlhs_A0
      _ ≤ integrityMetricLeading n σ (m : ℝ) (p_star m : ℝ) -
            integrityMetricLeading n σ (m : ℝ) (p_crit m) := hmid
      _ ≤ (integrityMetricLeading n σ (m : ℝ) (p_ref m : ℝ) -
            integrityMetricLeading n σ (m : ℝ) (p_crit m)) +
          C₃ * ((p_ref m : ℝ)⁻¹ ^ 3 - (p_star m : ℝ)⁻¹ ^ 3) +
          K * (((p_star m : ℝ) ^ (7 / 2 : ℝ))⁻¹ +
            (((m - p_star m : ℕ) : ℝ) * (p_star m : ℝ) ^ 2)⁻¹) +
          C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) := hstep8
      _ ≤ C_diff * (m : ℝ) ^ (-(8 / 3 : ℝ)) +
          (|C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) * (m : ℝ) ^ (-(8 / 3 : ℝ)) +
            |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) - p_crit m| *
              (m : ℝ) ^ (-(8 / 3 : ℝ))) +
          K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) * (m : ℝ) ^ (-(7 / 3 : ℝ)) +
          C_E * (m : ℝ) ^ (-(7 / 3 : ℝ)) :=
            add_le_add (add_le_add (add_le_add href_bd.1 hC3_split) hE_star_73) href_E
      _ = |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) -
        p_crit m| * (m : ℝ) ^ (-(8 / 3 : ℝ)) +
          (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6)) * (m : ℝ) ^ (-(8 / 3 : ℝ)) +
          (K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) + C_E) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
            ring
      _ ≤ |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) -
        p_crit m| * (m : ℝ) ^ (-(8 / 3 : ℝ)) +
          (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6)) * (m : ℝ) ^ (-(7 / 3 : ℝ)) +
          (K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) + C_E) * (m : ℝ) ^ (-(7 / 3 : ℝ)) :=
            add_le_add (add_le_add le_rfl h83_73) le_rfl
      _ = |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) -
        p_crit m| * (m : ℝ) ^ (-(8 / 3 : ℝ)) +
          (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) +
            K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) + C_E) * (m : ℝ) ^ (-(7 / 3 : ℝ)) := by
            ring
  have hmul_83 := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hm0.le (8 / 3))
  have hr_cancel : (m : ℝ) ^ (-(8 / 3 : ℝ)) * (m : ℝ) ^ (8 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hm0, neg_add_cancel, Real.rpow_zero]
  have hr_13 : (m : ℝ) ^ (-(7 / 3 : ℝ)) * (m : ℝ) ^ (8 / 3 : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hm0]; norm_num
  have hquad_u : ((p_star m : ℝ) - p_crit m) ^ 2 ≤
      B₁ * |(p_star m : ℝ) - p_crit m| + B₂ * (m : ℝ) ^ (1 / 3 : ℝ) := by
    have hl : A₀ * ((p_star m : ℝ) - p_crit m) ^ 2 =
        A₀ * (m : ℝ) ^ (-(8 / 3 : ℝ)) * ((p_star m : ℝ) - p_crit m) ^ 2 *
          (m : ℝ) ^ (8 / 3 : ℝ) := by
      calc A₀ * ((p_star m : ℝ) - p_crit m) ^ 2
          = A₀ * 1 * ((p_star m : ℝ) - p_crit m) ^ 2 := by ring
        _ = A₀ * ((m : ℝ) ^ (-(8 / 3 : ℝ)) * (m : ℝ) ^ (8 / 3 : ℝ)) *
              ((p_star m : ℝ) - p_crit m) ^ 2 := by rw [hr_cancel]
        _ = _ := by ring
    have hr : (|C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) - p_crit m| *
          (m : ℝ) ^ (-(8 / 3 : ℝ)) +
        (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) +
          K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) + C_E) * (m : ℝ) ^ (-(7 / 3 : ℝ))) *
          (m : ℝ) ^ (8 / 3 : ℝ) =
        A₀ * (B₁ * |(p_star m : ℝ) - p_crit m| + B₂ * (m : ℝ) ^ (1 / 3 : ℝ)) := by
      have hB1 : A₀ * B₁ = |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) := by
        dsimp only [B₁]; exact mul_div_cancel₀ _ hA₀.ne'
      have hB2 : A₀ * B₂ =
          C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) +
            K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) + C_E := by
        dsimp only [B₂]; exact mul_div_cancel₀ _ hA₀.ne'
      calc _ = |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) - p_crit m| *
              ((m : ℝ) ^ (-(8 / 3 : ℝ)) * (m : ℝ) ^ (8 / 3 : ℝ)) +
            (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) +
              K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) + C_E) *
              ((m : ℝ) ^ (-(7 / 3 : ℝ)) * (m : ℝ) ^ (8 / 3 : ℝ)) := by ring
        _ = |C₃| * (48 * c₁ ^ 2 / (c₁ / 4) ^ 6) * |(p_star m : ℝ) - p_crit m| +
            (C_diff + |C₃| * (12 * c₁ ^ 2 / (c₁ / 4) ^ 6) +
              K * ((c₁ / 4) ^ (-(7 / 2 : ℝ)) + 32 / c₁ ^ 2) + C_E) *
              (m : ℝ) ^ (1 / 3 : ℝ) := by
              rw [hr_cancel, hr_13, mul_one]
        _ = A₀ * B₁ * |(p_star m : ℝ) - p_crit m| + A₀ * B₂ * (m : ℝ) ^ (1 / 3 : ℝ) := by
              rw [hB1, hB2]
        _ = A₀ * (B₁ * |(p_star m : ℝ) - p_crit m| + B₂ * (m : ℝ) ^ (1 / 3 : ℝ)) := by
              ring
    rw [← hl, hr] at hmul_83
    exact (mul_le_mul_iff_of_pos_left hA₀).1 hmul_83
  have hu_le := quad_rpow_bound_to_rpow_one_sixth hm1 hB₁ hB₂ hquad_u
  set s := (m : ℝ) ^ (1 / 6 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hm0 _
  have hs_ge1 : 1 ≤ s := Real.one_le_rpow hm1 (by norm_num)
  have hcrit_16 : |p_crit m - optimalTrainingSize n (m : ℝ)| ≤ max C_crit 0 * s := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hcrit_bd
    exact (hcrit_bd.trans (le_max_left C_crit 0)).trans
      (le_mul_of_one_le_right (le_max_right C_crit 0) hs_ge1)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hs_pos.le]
  calc |(p_star m : ℝ) - optimalTrainingSize n (m : ℝ)|
      ≤ |(p_star m : ℝ) - p_crit m| + |p_crit m - optimalTrainingSize n (m : ℝ)| := by
          have heq : (p_star m : ℝ) - optimalTrainingSize n (m : ℝ) =
              ((p_star m : ℝ) - p_crit m) + (p_crit m - optimalTrainingSize n (m : ℝ)) := by ring
          rw [heq]; exact abs_add_le _ _
    _ ≤ (B₁ + Real.sqrt B₂ + 1) * s + max C_crit 0 * s := add_le_add hu_le hcrit_16
    _ = (B₁ + Real.sqrt B₂ + 1 + max C_crit 0) * s := by ring

/-- **Global Minimizer Approximation (`O(m^{1/6})`)**: For `0 < n`, `S.PosDef`, `0 < α`, `0 < σ`,
every global minimizer sequence `p_star : ℕ → ℕ` of `jointIntegrityMetric` over `1 ≤ p < m`
satisfies `p_star m - optimalTrainingSize n m = O(m^{1/6})` as `m → ∞`. -/
theorem isBigO_global_minimizer_sub_optimalTrainingSize {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {p_star : ℕ → ℕ}
    (hp_min : IsGlobalMinimizerSeq S α c σ p_star) :
    (fun m : ℕ ↦ (p_star m : ℝ) - optimalTrainingSize n (m : ℝ))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (1 / 6 : ℝ)) :=
  isBigO_Ico_minimizer_sub_optimalTrainingSize hn le_rfl hS hα c hσ hp_min

/-- **Restricted Minimizer Approximation (`n ≤ p < m`, Section 4 line 314)**:
Any sequence `p_star : ℕ → ℕ` that eventually minimizes `jointIntegrityMetric` over `n ≤ p < m`
also satisfies `p_star m - optimalTrainingSize n m = O(m^{1/6})` as `m → ∞`. -/
theorem isBigO_Ico_n_minimizer_sub_optimalTrainingSize {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {p_star : ℕ → ℕ}
    (hp_min : ∀ᶠ m : ℕ in atTop, ∃ hp_lt : p_star m < m, n ≤ p_star m ∧
      ∀ p : ℕ, ∀ hp : p < m, n ≤ p →
        jointIntegrityMetric m (p_star m) (le_of_lt hp_lt) S α c σ ≤
          jointIntegrityMetric m p (le_of_lt hp) S α c σ) :
    (fun m : ℕ ↦ (p_star m : ℝ) - optimalTrainingSize n (m : ℝ))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (1 / 6 : ℝ)) :=
  isBigO_Ico_minimizer_sub_optimalTrainingSize hn hn hS hα c hσ hp_min

/-! ### 3. Two-term asymptotic limits and train/test ratio limit for global minimizers -/

private lemma tendsto_diff_div_rpow_zero {n : ℕ} {p_star : ℕ → ℕ}
    (hO : (fun m : ℕ ↦ (p_star m : ℝ) - optimalTrainingSize n (m : ℝ))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (1 / 6 : ℝ)))
    {s : ℝ} (hs : 1 / 6 < s) :
    Tendsto (fun m : ℕ ↦ ((p_star m : ℝ) - optimalTrainingSize n (m : ℝ)) / (m : ℝ) ^ s)
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 / 6 - s)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_nat_rpow_neg_zero (show 0 < s - 1 / 6 by linarith)
  have hO' : (fun m : ℕ ↦ ((p_star m : ℝ) - optimalTrainingSize n (m : ℝ)) / (m : ℝ) ^ s)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (1 / 6 - s)) := by
    refine (hO.mul (Asymptotics.isBigO_refl (fun m : ℕ ↦ ((m : ℝ) ^ s)⁻¹) atTop)).congr'
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    rw [← Real.rpow_neg hm0.le, ← Real.rpow_add hm0, ← sub_eq_add_neg]
  exact hO'.trans_tendsto h0

/-- Leading coefficient limit `p_star(m) / m^{2/3} → n^{1/3}(2 + n)^{1/3}` for EVERY integer
global minimizer sequence `p_star` of `jointIntegrityMetric`. -/
theorem tendsto_global_minimizer_div_rpow_two_thirds {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {p_star : ℕ → ℕ}
    (hp_min : IsGlobalMinimizerSeq S α c σ p_star) :
    Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ))
      atTop (𝓝 (optimalSplitCoeff1 n)) := by
  have h1 := (tendsto_optimalTrainingSize_div_rpow_two_thirds n).comp tendsto_natCast_atTop_atTop
  have h2 := tendsto_diff_div_rpow_zero
    (isBigO_global_minimizer_sub_optimalTrainingSize hn hS hα c hσ hp_min)
    (by norm_num : (1 / 6 : ℝ) < 2 / 3)
  simpa only [Function.comp_apply, add_zero] using (h1.add h2).congr'
    (Eventually.of_forall fun m ↦ by dsimp only [Function.comp_apply]; ring)

/-- Second-order coefficient limit `(p_star(m) - c₁(n) m^{2/3}) / m^{1/3} → -c₂(n)` for EVERY
integer global minimizer sequence `p_star` of `jointIntegrityMetric`. -/
theorem tendsto_global_minimizer_sub_coeff1_div_rpow_one_third {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {p_star : ℕ → ℕ}
    (hp_min : IsGlobalMinimizerSeq S α c σ p_star) :
    Tendsto (fun m : ℕ ↦
        ((p_star m : ℝ) - optimalSplitCoeff1 n * (m : ℝ) ^ (2 / 3 : ℝ)) / (m : ℝ) ^ (1 / 3 : ℝ))
      atTop (𝓝 (-optimalSplitCoeff2 n)) := by
  have h1 := (tendsto_sub_coeff1_div_rpow_one_third n).comp tendsto_natCast_atTop_atTop
  have h2 := tendsto_diff_div_rpow_zero
    (isBigO_global_minimizer_sub_optimalTrainingSize hn hS hα c hσ hp_min)
    (by norm_num : (1 / 6 : ℝ) < 1 / 3)
  simpa only [Function.comp_apply, add_zero] using (h1.add h2).congr'
    (Eventually.of_forall fun m ↦ by dsimp only [Function.comp_apply]; ring)

/-- **Theorem 6, training-to-testing ratio limit**: For EVERY integer global minimizer sequence
`p_star` of `jointIntegrityMetric`, `p_star(m) / (m - p_star(m)) → 0` as `m → ∞`. -/
theorem tendsto_global_minimizer_train_test_ratio_zero {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {p_star : ℕ → ℕ}
    (hp_min : IsGlobalMinimizerSeq S α c σ p_star) :
    Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / ((m : ℝ) - (p_star m : ℝ))) atTop (𝓝 0) := by
  have h23 := tendsto_global_minimizer_div_rpow_two_thirds hn hS hα c hσ hp_min
  have hself : Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    have hmul := h23.mul (tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < 1 / 3))
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    rw [Real.rpow_neg hm0.le, ← div_eq_mul_inv, div_div, ← Real.rpow_add hm0,
      show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hlim : Tendsto
      (fun m : ℕ ↦ ((p_star m : ℝ) / (m : ℝ)) / (1 - (p_star m : ℝ) / (m : ℝ)))
      atTop (𝓝 (0 / (1 - 0))) :=
    hself.div (tendsto_const_nhds.sub hself) (by norm_num)
  rw [sub_zero, zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm0 : (0 : ℝ) ≠ (m : ℝ) := (Nat.cast_pos.2 (by omega : 0 < m)).ne
  rw [one_sub_div hm0.symm, div_div_div_cancel_right₀ hm0.symm]

/-- Leading coefficient limit `p_star(m) / m^{2/3} → n^{1/3}(2 + n)^{1/3}` for minimizers of
the literal single-space expected loss on arbitrary probability spaces `(Ω m, P m)`. -/
theorem tendsto_fullIntegrityMetricLoss_minimizer_div_rpow_two_thirds {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)} {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    {X : ∀ m, Ω m → Matrix (Fin m) (Fin n) ℝ}
    {b : ∀ m, Ω m → EuclideanSpace ℝ (Fin n)}
    {ε : ∀ m, Ω m → EuclideanSpace ℝ (Fin m)}
    (hX : ∀ m, HasGaussianRows (P m) (X m) S)
    (hb : ∀ m, HasLaw (b m)
      (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P m))
    (hε : ∀ m, HasLaw (ε m) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) (P m))
    (hX_ind : ∀ m, IndepFun (X m) (fun ω ↦ (b m ω, ε m ω)) (P m))
    (hbε_ind : ∀ m, IndepFun (b m) (ε m) (P m))
    {p_star : ℕ → ℕ}
    (hp_min : ∀ᶠ m : ℕ in atTop, ∃ hp_lt : p_star m < m, 1 ≤ p_star m ∧
      ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
        (∫ ω, fullIntegrityMetricLoss (le_of_lt hp_lt) (X m ω) α σ
          (b m ω).ofLp (ε m ω).ofLp ∂P m) ≤
          ∫ ω, fullIntegrityMetricLoss (le_of_lt hp) (X m ω) α σ
            (b m ω).ofLp (ε m ω).ofLp ∂P m) :
    Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ))
      atTop (𝓝 (optimalSplitCoeff1 n)) :=
  tendsto_global_minimizer_div_rpow_two_thirds hn hS hα c hσ
    (isGlobalMinimizerSeq_of_fullIntegrityMetricLoss hS.posSemidef hα c σ
      hX hb hε hX_ind hbε_ind hp_min)

/-- Second-order coefficient limit `(p_star(m) - c₁(n) m^{2/3}) / m^{1/3} → -c₂(n)` for
minimizers of the literal single-space expected loss on arbitrary `(Ω m, P m)`. -/
theorem tendsto_fullIntegrityMetricLoss_minimizer_sub_coeff1_div_rpow_one_third {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)} {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    {X : ∀ m, Ω m → Matrix (Fin m) (Fin n) ℝ}
    {b : ∀ m, Ω m → EuclideanSpace ℝ (Fin n)}
    {ε : ∀ m, Ω m → EuclideanSpace ℝ (Fin m)}
    (hX : ∀ m, HasGaussianRows (P m) (X m) S)
    (hb : ∀ m, HasLaw (b m)
      (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P m))
    (hε : ∀ m, HasLaw (ε m) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) (P m))
    (hX_ind : ∀ m, IndepFun (X m) (fun ω ↦ (b m ω, ε m ω)) (P m))
    (hbε_ind : ∀ m, IndepFun (b m) (ε m) (P m))
    {p_star : ℕ → ℕ}
    (hp_min : ∀ᶠ m : ℕ in atTop, ∃ hp_lt : p_star m < m, 1 ≤ p_star m ∧
      ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
        (∫ ω, fullIntegrityMetricLoss (le_of_lt hp_lt) (X m ω) α σ
          (b m ω).ofLp (ε m ω).ofLp ∂P m) ≤
          ∫ ω, fullIntegrityMetricLoss (le_of_lt hp) (X m ω) α σ
            (b m ω).ofLp (ε m ω).ofLp ∂P m) :
    Tendsto (fun m : ℕ ↦
        ((p_star m : ℝ) - optimalSplitCoeff1 n * (m : ℝ) ^ (2 / 3 : ℝ)) / (m : ℝ) ^ (1 / 3 : ℝ))
      atTop (𝓝 (-optimalSplitCoeff2 n)) :=
  tendsto_global_minimizer_sub_coeff1_div_rpow_one_third hn hS hα c hσ
    (isGlobalMinimizerSeq_of_fullIntegrityMetricLoss hS.posSemidef hα c σ
      hX hb hε hX_ind hbε_ind hp_min)

/-- Training-to-testing ratio limit `p_star(m) / (m - p_star(m)) → 0` for minimizers of the
literal single-space expected loss on arbitrary probability spaces `(Ω m, P m)`. -/
theorem tendsto_fullIntegrityMetricLoss_minimizer_train_test_ratio_zero {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)} {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    {X : ∀ m, Ω m → Matrix (Fin m) (Fin n) ℝ}
    {b : ∀ m, Ω m → EuclideanSpace ℝ (Fin n)}
    {ε : ∀ m, Ω m → EuclideanSpace ℝ (Fin m)}
    (hX : ∀ m, HasGaussianRows (P m) (X m) S)
    (hb : ∀ m, HasLaw (b m)
      (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P m))
    (hε : ∀ m, HasLaw (ε m) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) (P m))
    (hX_ind : ∀ m, IndepFun (X m) (fun ω ↦ (b m ω, ε m ω)) (P m))
    (hbε_ind : ∀ m, IndepFun (b m) (ε m) (P m))
    {p_star : ℕ → ℕ}
    (hp_min : ∀ᶠ m : ℕ in atTop, ∃ hp_lt : p_star m < m, 1 ≤ p_star m ∧
      ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
        (∫ ω, fullIntegrityMetricLoss (le_of_lt hp_lt) (X m ω) α σ
          (b m ω).ofLp (ε m ω).ofLp ∂P m) ≤
          ∫ ω, fullIntegrityMetricLoss (le_of_lt hp) (X m ω) α σ
            (b m ω).ofLp (ε m ω).ofLp ∂P m) :
    Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / ((m : ℝ) - (p_star m : ℝ))) atTop (𝓝 0) :=
  tendsto_global_minimizer_train_test_ratio_zero hn hS hα c hσ
    (isGlobalMinimizerSeq_of_fullIntegrityMetricLoss hS.posSemidef hα c σ
      hX hb hε hX_ind hbε_ind hp_min)

end Papers.arxiv_2504_19231

end

