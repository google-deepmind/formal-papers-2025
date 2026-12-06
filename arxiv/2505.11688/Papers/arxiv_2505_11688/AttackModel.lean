module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11688.Assumptions
public import Papers.arxiv_2505_11688.Estimator

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2505_11688.SubGaussian

/-!
# Adversarial Attack Probability, Stride Independence, and Joint Non-Vacuity Witness

Bernoulli(`p`) adversarial attack gating, consecutive attack-free window probabilities,
signed-indicator expectations, joint and stride-window independence assembly, and an explicit joint
non-vacuity witness for Jihun Kim, Yuchen Fang, and Javad Lavaei, *On the Sharp Input-Output
Analysis of Nonlinear Systems under Adversarial Attacks* (`arXiv:2505.11688v3`):
- **Adversarial attack probability and attack-free windows** (`HasBoundedAttackProb`,
  `one_sub_attack_pow_gt_half`, `prob_attackFreeWindow_eq`,
  `integral_signedIndicator_attackFreeWindow`, `prob_disturbanceResidual_eq_zero_ge`).
- **Joint and stride-window independence assembly** (`iIndepFun_input_attack_pair`,
  `indepFun_inputWindow_attackFreeIndicator`, `StrideIdx`, `iIndepFun_stride_pair_windows`,
  `iIndepFun_stride_windows`).
- **Joint non-vacuity witness** (`exists_contractive_exciting_attacked_witness`).

## Main declarations

- `HasBoundedAttackProb`, `hasBoundedAttackProb_iff`, `HasBoundedAttackProb.isProbabilityMeasure`,
  `one_sub_attack_pow_gt_half`, `two_mul_one_sub_attack_pow_sub_one_pos`,
  `two_mul_one_sub_attack_pow_sub_one_le_one`, `HasBoundedAttackProb.one_sub_pow_gt_half`,
  `HasBoundedAttackProb.two_mul_one_sub_pow_sub_one_bounds`.
- `prob_ξ_eq_zero`, `prob_attackFreeWindow_eq`, `measurable_signedIndicator_attackFreeWindow`,
  `integral_signedIndicator_attackFreeWindow`, `prob_disturbanceResidual_eq_zero_ge`.
- `iIndepFun_input_attack_pair`, `indepFun_inputWindow_attackFreeIndicator`, `StrideIdx`,
  `iIndepFun_stride_pair_windows`, `iIndepFun_stride_windows`.
- `exists_contractive_exciting_attacked_witness`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- `Assumption 2.8`, `Eq. (11)`, `Remark 2.9`:
  `HasBoundedAttackProb`, `hasBoundedAttackProb_iff`, `one_sub_attack_pow_gt_half`,
  `two_mul_one_sub_attack_pow_sub_one_pos`, `two_mul_one_sub_attack_pow_sub_one_le_one`,
  `HasBoundedAttackProb.one_sub_pow_gt_half`,
  `HasBoundedAttackProb.two_mul_one_sub_pow_sub_one_bounds`, `prob_ξ_eq_zero`,
  `prob_attackFreeWindow_eq`, `prob_disturbanceResidual_eq_zero_ge`.
- Attack-free expectation step in `Lemma D.3` and stride partitioning (`Lemma D.5`,
  `Theorem D.8`):
  `measurable_signedIndicator_attackFreeWindow`, `integral_signedIndicator_attackFreeWindow`,
  `iIndepFun_input_attack_pair`, `indepFun_inputWindow_attackFreeIndicator`, `StrideIdx`,
  `iIndepFun_stride_pair_windows`, `iIndepFun_stride_windows`.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### 1. Adversarial Attack Probability, Attack-Free Windows, and Independence Assembly -/

section AttackProbAndIndependence

/-- Adversarial attack probability hypothesis with memory length `τ ≥ 1` and horizon `T`:
`0 ≤ p < 1 / (2 * τ)` and there exists an i.i.d. `Bernoulli(p)` sequence `ξ 0, ..., ξ (T - 1)`,
jointly independent of the control tuple `(u 0, ..., u (T - 1))` and adaptedly independent of
`ioSigmaAlgebra x₀ u w t` at each step `t < T`, such that `{ξ_t = 0} ⊆ {w_t = 0}`. -/
structure HasBoundedAttackProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n m d : ℕ} (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (τ T : ℕ) (p : ℝ) : Prop where
  /-- Positive input memory length `1 ≤ τ`. -/
  τ_pos : 1 ≤ τ
  /-- Nonnegativity of the attack probability `0 ≤ p`. -/
  p_nonneg : 0 ≤ p
  /-- Strict permissible attack rate `p < 1 / (2 * τ)`. -/
  p_lt : p < 1 / (2 * (τ : ℝ))
  /-- Existence of independent `Bernoulli(p)` attack gates `ξ` governing `{w_t = 0}`. -/
  exists_bernoulli :
    ∃ ξ : ℕ → Ω → ℝ, (∀ t < T, Measurable (ξ t)) ∧
      (∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧ μ.real {ω | ξ t ω = 1} = p) ∧
      iIndepFun (fun i : Fin T ↦ ξ i.val) μ ∧
      IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ ∧
      (∀ t < T, Indep (MeasurableSpace.comap (ξ t) inferInstance) (ioSigmaAlgebra x₀ u w t) μ) ∧
      (∀ t < T, ∀ ω, ξ t ω = 0 → w t ω = 0)

@[simp, grind =]
theorem hasBoundedAttackProb_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d : ℕ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {τ T : ℕ} {p : ℝ} :
    HasBoundedAttackProb μ x₀ u w τ T p ↔
      1 ≤ τ ∧ 0 ≤ p ∧ p < 1 / (2 * (τ : ℝ)) ∧
      ∃ ξ : ℕ → Ω → ℝ, (∀ t < T, Measurable (ξ t)) ∧
        (∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧ μ.real {ω | ξ t ω = 1} = p) ∧
        iIndepFun (fun i : Fin T ↦ ξ i.val) μ ∧
        IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ ∧
        (∀ t < T, Indep (MeasurableSpace.comap (ξ t) inferInstance) (ioSigmaAlgebra x₀ u w t) μ) ∧
        (∀ t < T, ∀ ω, ξ t ω = 0 → w t ω = 0) := by
  exact ⟨fun h ↦ ⟨h.τ_pos, h.p_nonneg, h.p_lt, h.exists_bernoulli⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Any measure supporting `HasBoundedAttackProb` is a probability measure. -/
theorem HasBoundedAttackProb.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m d : ℕ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {τ T : ℕ} {p : ℝ} (h : HasBoundedAttackProb μ x₀ u w τ T p) : IsProbabilityMeasure μ := by
  obtain ⟨ξ, _, _, hξ_indep, _, _, _⟩ := h.exists_bernoulli
  exact hξ_indep.isProbabilityMeasure

private lemma one_sub_nat_mul_le_pow {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp1)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg p)]

/-- Under `1 ≤ τ` and `p < 1 / (2 * τ)`, the `τ`-step survival probability satisfies
`1 / 2 < (1 - p) ^ τ`. -/
theorem one_sub_attack_pow_gt_half {τ : ℕ} {p : ℝ} (hτ : 1 ≤ τ) (hp : p < 1 / (2 * (τ : ℝ))) :
    1 / 2 < (1 - p) ^ τ := by
  have hτ_one : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have h2τ_pos : (0 : ℝ) < 2 * (τ : ℝ) := by linarith
  have hp_half : p < 1 / 2 := hp.trans_le (one_div_le_one_div_of_le two_pos (by linarith))
  have hbern := one_sub_nat_mul_le_pow (show p ≤ 1 by linarith) τ
  have hmul : (τ : ℝ) * p < 1 / 2 := by linarith [(lt_div_iff₀ h2τ_pos).mp hp]
  linarith

/-- Strict positivity of the expected signed attack-free margin factor `2 * (1 - p) ^ τ - 1` when
`1 ≤ τ` and `p < 1 / (2 * τ)`. -/
theorem two_mul_one_sub_attack_pow_sub_one_pos {τ : ℕ} {p : ℝ} (hτ : 1 ≤ τ)
    (hp : p < 1 / (2 * (τ : ℝ))) : 0 < 2 * (1 - p) ^ τ - 1 := by
  linarith [one_sub_attack_pow_gt_half hτ hp]

/-- Upper bound `2 * (1 - p) ^ τ - 1 ≤ 1` for every `τ : ℕ` and `0 ≤ p ≤ 1`. -/
theorem two_mul_one_sub_attack_pow_sub_one_le_one {τ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (1 - p) ^ τ - 1 ≤ 1 := by
  linarith [pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith : 1 - p ≤ 1) (n := τ)]

/-- Under `HasBoundedAttackProb`, `1 / 2 < (1 - p) ^ τ`. -/
theorem HasBoundedAttackProb.one_sub_pow_gt_half {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m d : ℕ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {τ T : ℕ} {p : ℝ} (h : HasBoundedAttackProb μ x₀ u w τ T p) : 1 / 2 < (1 - p) ^ τ := by
  exact one_sub_attack_pow_gt_half h.τ_pos h.p_lt

/-- Under `HasBoundedAttackProb`, `0 < 2 * (1 - p) ^ τ - 1` and `2 * (1 - p) ^ τ - 1 ≤ 1`. -/
theorem HasBoundedAttackProb.two_mul_one_sub_pow_sub_one_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m d : ℕ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {τ T : ℕ} {p : ℝ} (h : HasBoundedAttackProb μ x₀ u w τ T p) :
    0 < 2 * (1 - p) ^ τ - 1 ∧ 2 * (1 - p) ^ τ - 1 ≤ 1 := by
  have hτ_one : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr h.τ_pos
  have hp_half : p < 1 / 2 := h.p_lt.trans_le (one_div_le_one_div_of_le two_pos (by linarith))
  exact ⟨two_mul_one_sub_attack_pow_sub_one_pos h.τ_pos h.p_lt,
    two_mul_one_sub_attack_pow_sub_one_le_one h.p_nonneg (by linarith)⟩

/-- For a `{0, 1}`-valued measurable random variable `ξ t` (`t < T`) on a probability space with
`μ.real {ξ t = 1} = p`, the complementary event `{ξ t = 0}` has probability `1 - p`. -/
theorem prob_ξ_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ} {ξ : ℕ → Ω → ℝ} {p : ℝ} (hξ_meas : ∀ t < T, Measurable (ξ t))
    (hξ_bern : ∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧ μ.real {ω | ξ t ω = 1} = p)
    {t : ℕ} (ht : t < T) : μ.real {ω | ξ t ω = 0} = 1 - p := by
  have h1_meas : MeasurableSet {ω | ξ t ω = 1} :=
    measurableSet_eq_fun (hξ_meas t ht) measurable_const
  have hset : {ω | ξ t ω = 0} = ({ω | ξ t ω = 1})ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact ⟨fun h0 h1 ↦ zero_ne_one (h0.symm.trans h1),
      fun hne ↦ ((hξ_bern t ht).1 ω).resolve_right hne⟩
  rw [hset, measureReal_def, measure_compl h1_meas (measure_ne_top μ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← measureReal_def, (hξ_bern t ht).2]

/-- Exact probability `(1 - p) ^ τ` of a `τ`-step consecutive attack-free window
`{∀ k ∈ Finset.Icc 1 τ, ξ (t - k) = 0}` for `τ ≤ t < T`. -/
theorem prob_attackFreeWindow_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ T : ℕ} {ξ : ℕ → Ω → ℝ} {p : ℝ}
    (hξ_meas : ∀ t < T, Measurable (ξ t))
    (hξ_bern : ∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧ μ.real {ω | ξ t ω = 1} = p)
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ) {t : ℕ} (hτ : τ ≤ t) (ht : t < T) :
    μ.real {ω | ∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0} = (1 - p) ^ τ := by
  let idx : ↥(Finset.Icc 1 τ) → Fin T := fun k ↦
    ⟨t - k.1, by have := Finset.mem_Icc.mp k.2; omega⟩
  have hinj : Function.Injective idx := fun k₁ k₂ heq ↦ by
    have := Finset.mem_Icc.mp k₁.2; have := Finset.mem_Icc.mp k₂.2
    have hval : t - k₁.1 = t - k₂.1 := congrArg Fin.val heq; exact Subtype.ext (by omega)
  have hsub_indep : iIndepFun (fun k : ↥(Finset.Icc 1 τ) ↦ ξ (t - k.1)) μ := hξ_indep.precomp hinj
  have hEvent : {ω | ∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0} =
      ⋂ k : ↥(Finset.Icc 1 τ), {ω | ξ (t - k.1) ω = 0} := by ext ω; simp [Set.mem_iInter]
  have hprod : μ {ω | ∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0} =
      ∏ k : ↥(Finset.Icc 1 τ), μ {ω | ξ (t - k.1) ω = 0} := by
    rw [hEvent]
    exact hsub_indep.meas_iInter fun _ ↦ ⟨{(0 : ℝ)}, MeasurableSet.singleton 0, rfl⟩
  rw [measureReal_def, hprod, ENNReal.toReal_prod]
  have hterm : ∀ k : ↥(Finset.Icc 1 τ), (μ {ω | ξ (t - k.1) ω = 0}).toReal = 1 - p := fun k ↦ by
    have := Finset.mem_Icc.mp k.2; exact prob_ξ_eq_zero hξ_meas hξ_bern (by omega)
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc]
  rw [show τ + 1 - 1 = τ by omega]

private lemma measurableSet_attackFreeWindow {Ω : Type*} [MeasurableSpace Ω]
    {τ T t : ℕ} {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ s < T, Measurable (ξ s)) (ht : t < T) :
    MeasurableSet {ω | ∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0} := by
  rw [show {ω | ∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0} =
    ⋂ k ∈ Finset.Icc 1 τ, {ω | ξ (t - k) ω = 0} by ext ω; simp]
  exact Finset.measurableSet_biInter _ fun k hk ↦ by
    have := Finset.mem_Icc.mp hk
    exact measurableSet_eq_fun (hξ_meas (t - k) (by omega)) measurable_const

/-- Measurability of the signed indicator of the `τ`-step consecutive attack-free window. -/
theorem measurable_signedIndicator_attackFreeWindow {Ω : Type*} [MeasurableSpace Ω]
    {τ T t : ℕ} {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ s < T, Measurable (ξ s)) (ht : t < T) :
    Measurable (fun ω ↦ signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0)) := by
  classical
  have hE := measurableSet_attackFreeWindow (τ := τ) hξ_meas ht
  rw [show (fun ω ↦ signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0)) =
    fun ω ↦ if ω ∈ {ω' | ∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω' = 0} then (1 : ℝ) else -1 by
      ext ω; rw [signedIndicator_def]; rfl]
  exact Measurable.ite hE measurable_const measurable_const

/-- Expectation `2 * (1 - p) ^ τ - 1` of the `±1`-valued signed indicator of the `τ`-step
consecutive attack-free window for `τ ≤ t < T`. -/
theorem integral_signedIndicator_attackFreeWindow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {τ T : ℕ} {ξ : ℕ → Ω → ℝ} {p : ℝ}
    (hξ_meas : ∀ t < T, Measurable (ξ t))
    (hξ_bern : ∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧ μ.real {ω | ξ t ω = 1} = p)
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ) {t : ℕ} (hτ : τ ≤ t) (ht : t < T) :
    ∫ ω, signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) ∂μ = 2 * (1 - p) ^ τ - 1 := by
  set E : Set Ω := {ω | ∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0}
  have hE : MeasurableSet E := measurableSet_attackFreeWindow hξ_meas ht
  have hpt : (fun ω ↦ signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0)) =
      fun ω ↦ 2 * (E.indicator 1 ω : ℝ) - 1 := by
    ext ω; by_cases hω : ∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0
    · rw [signedIndicator_of_true hω, Set.indicator_of_mem hω, Pi.one_apply]; ring
    · rw [signedIndicator_of_false hω, Set.indicator_of_notMem hω]; ring
  have hint_ind : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hE
  rw [hpt, integral_sub (hint_ind.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_one hE, integral_const, probReal_univ, one_smul,
    prob_attackFreeWindow_eq hξ_meas hξ_bern hξ_indep hτ ht]

/-- Under `HasBoundedAttackProb`, for every `τ ≤ t < T`, the probability that the finite-memory
disturbance residual `disturbanceResidual` vanishes at step `t` is at least `(1 - p) ^ τ` and
strictly exceeds `1 / 2`. -/
theorem prob_disturbanceResidual_eq_zero_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m d r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (ρ : ℝ) {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {τ T : ℕ} {p : ℝ}
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) {t : ℕ} (hτ : τ ≤ t) (ht : t < T) :
    (1 - p) ^ τ ≤
        μ.real {ω | disturbanceResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t = 0} ∧
      1 / 2 <
        μ.real {ω | disturbanceResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t = 0} := by
  have := hAtt.isProbabilityMeasure
  obtain ⟨ξ, hξ_meas, hξ_bern, hξ_indep, _, _, hξw⟩ := hAtt.exists_bernoulli
  have hsub : {ω | ∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0} ⊆
      {ω | disturbanceResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t = 0} :=
    fun ω hω ↦ disturbanceResidual_eq_zero_of_window_zero f g ρ (x₀ ω)
      (fun s ↦ u s ω) (fun s ↦ w s ω) fun k hk ↦ by
        have := Finset.mem_Icc.mp hk; exact hξw (t - k) (by omega) ω (hω k hk)
  have hle : (1 - p) ^ τ ≤
      μ.real {ω | disturbanceResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t = 0} := by
    rw [← prob_attackFreeWindow_eq hξ_meas hξ_bern hξ_indep hτ ht]
    exact measureReal_mono hsub (measure_ne_top μ _)
  exact ⟨hle, hAtt.one_sub_pow_gt_half.trans_le hle⟩

/-- Mutual independence of the joint input-attack pairs `i ↦ (u i, ξ i)` across `i : Fin T`
whenever `(u i)_{i < T}` are mutually independent, `(ξ i)_{i < T}` are mutually independent, and
the full attack tuple `(ξ i)_{i < T}` is independent of the full control tuple `(u i)_{i < T}`. -/
theorem iIndepFun_input_attack_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {ξ : ℕ → Ω → ℝ}
    (hu_meas : ∀ t < T, Measurable (u t)) (hξ_meas : ∀ t < T, Measurable (ξ t))
    (hu_indep : iIndepFun (fun i : Fin T ↦ u i.val) μ)
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ)
    (hξu : IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ) :
    iIndepFun (fun i : Fin T ↦ fun ω ↦ (u i.val ω, ξ i.val ω)) μ := by
  have := hu_indep.isProbabilityMeasure
  let U_all : Ω → Fin T → EuclideanSpace ℝ (Fin m) := fun ω i ↦ u i.val ω
  let Ξ_all : Ω → Fin T → ℝ := fun ω i ↦ ξ i.val ω
  have hU_meas : Measurable U_all := Measurable.of_eval fun i : Fin T ↦ hu_meas i.val i.isLt
  have hΞ_meas : Measurable Ξ_all := Measurable.of_eval fun i : Fin T ↦ hξ_meas i.val i.isLt
  have hU_map : μ.map U_all = Measure.pi (fun i : Fin T ↦ μ.map (u i.val)) :=
    hu_indep.map_fun_eq_pi_map fun i ↦ (hu_meas i.val i.isLt).aemeasurable
  have hΞ_map : μ.map Ξ_all = Measure.pi (fun i : Fin T ↦ μ.map (ξ i.val)) :=
    hξ_indep.map_fun_eq_pi_map fun i ↦ (hξ_meas i.val i.isLt).aemeasurable
  have hprod_all : μ.map (fun ω ↦ (U_all ω, Ξ_all ω)) = (μ.map U_all).prod (μ.map Ξ_all) :=
    hξu.symm.map_prod_eq_prod_map_map hU_meas.aemeasurable hΞ_meas.aemeasurable
  have hpair_i : ∀ i : Fin T,
      μ.map (fun ω ↦ (u i.val ω, ξ i.val ω)) = (μ.map (u i.val)).prod (μ.map (ξ i.val)) :=
    fun i ↦ (hξu.symm.comp (measurable_pi_apply i) (measurable_pi_apply i)).map_prod_eq_prod_map_map
      (hu_meas i.val i.isLt).aemeasurable (hξ_meas i.val i.isLt).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin T ↦ ((hu_meas i.val i.isLt).prodMk (hξ_meas i.val i.isLt)).aemeasurable)).mpr ?_
  simp_rw [hpair_i]
  let e := MeasurableEquiv.arrowProdEquivProdArrow (EuclideanSpace ℝ (Fin m)) ℝ (Fin T)
  apply e.map_measurableEquiv_injective
  have hmp := (measurePreserving_arrowProdEquivProdArrow (EuclideanSpace ℝ (Fin m)) ℝ (Fin T)
    (fun i ↦ μ.map (u i.val)) (fun i ↦ μ.map (ξ i.val))).map_eq
  have hpair_meas : Measurable (fun ω (i : Fin T) ↦ (u i.val ω, ξ i.val ω)) :=
    Measurable.of_eval fun i : Fin T ↦ (hu_meas i.val i.isLt).prodMk (hξ_meas i.val i.isLt)
  have hcomp : (⇑e ∘ fun ω (i : Fin T) ↦ (u i.val ω, ξ i.val ω)) =
      fun ω ↦ (U_all ω, Ξ_all ω) := rfl
  rw [Measure.map_map e.measurable hpair_meas, hcomp, hprod_all, hU_map, hΞ_map, hmp]

/-- At any step `t < T`, the truncated control window `inputWindow (u · ω) τ t` and the signed
consecutive attack-free indicator `signedIndicator (∀ k ∈ Icc 1 τ, ξ (t - k) = 0)` are independent
whenever the attack tuple `(ξ i)_{i < T}` is independent of `(u i)_{i < T}`. -/
theorem indepFun_inputWindow_attackFreeIndicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m τ T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {ξ : ℕ → Ω → ℝ}
    (hξu : IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ)
    {t : ℕ} (ht : t < T) :
    IndepFun (fun ω ↦ inputWindow (fun s ↦ u s ω) τ t)
      (fun ω ↦ signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0)) μ := by
  let projU : (Fin T → EuclideanSpace ℝ (Fin m)) →
      PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) :=
    fun U_vec ↦ WithLp.toLp 2 (fun j : Fin (τ + 1) ↦ U_vec ⟨t - j.val, by omega⟩)
  have hprojU : Measurable projU :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  let S_zero : Set (Fin T → ℝ) := ⋂ k ∈ Finset.Icc 1 τ, {Ξ_vec | Ξ_vec ⟨t - k, by omega⟩ = 0}
  have hS_zero : MeasurableSet S_zero :=
    Finset.measurableSet_biInter _ fun _ _ ↦
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  classical
  let projΞ : (Fin T → ℝ) → ℝ := fun Ξ_vec ↦ if Ξ_vec ∈ S_zero then 1 else -1
  have hprojΞ : Measurable projΞ := Measurable.ite hS_zero measurable_const measurable_const
  have hcomp := hξu.symm.comp hprojU hprojΞ
  have hL : (projU ∘ fun ω (i : Fin T) ↦ u i.val ω) =
      fun ω ↦ inputWindow (fun s ↦ u s ω) τ t := by
    ext ω : 1; rw [Function.comp_apply, inputWindow_def]
  have hR : (projΞ ∘ fun ω (i : Fin T) ↦ ξ i.val ω) =
      fun ω ↦ signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) := by
    ext ω
    simp only [Function.comp_apply, projΞ, S_zero, Set.mem_iInter, Set.mem_ofPred_eq,
      signedIndicator_def]
  rwa [hL, hR] at hcomp

/-- Subtype of time indices `t : Fin T` with `τ ≤ t` lying in a fixed residue class modulo
`τ + 1`, whose `(τ + 1)`-step lag windows `[t - τ, t]` are pairwise disjoint. -/
abbrev StrideIdx (τ T r₀ : ℕ) : Type :=
  {t : Fin T // τ ≤ t.val ∧ t.val % (τ + 1) = r₀}

private lemma nat_gap_of_lt_of_mod_eq {a b k : ℕ} (hlt : a < b) (hmod : a % k = b % k) :
    a + k ≤ b := by
  have hdiv1 := Nat.div_add_mod a k; have hdiv2 := Nat.div_add_mod b k
  have hq : a / k + 1 ≤ b / k := by
    by_contra! hle
    have := Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp hle); omega
  linarith [Nat.mul_le_mul_left k hq]

private lemma strideIdx_lag_injective (τ T r₀ : ℕ) :
    Function.Injective
      (fun p : (t : StrideIdx τ T r₀) × Fin (τ + 1) ↦
        (⟨p.1.1.val - p.2.val, by omega⟩ : Fin T)) := by
  intro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ heq
  have hval : t₁.1.val - j₁.val = t₂.1.val - j₂.val := congrArg Fin.val heq
  have ht₁ := t₁.2.1; have ht₂ := t₂.2.1; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
  have hmod : t₁.1.val % (τ + 1) = t₂.1.val % (τ + 1) := t₁.2.2.trans t₂.2.2.symm
  have ht_eq : t₁.1.val = t₂.1.val := by
    rcases lt_trichotomy t₁.1.val t₂.1.val with hlt | hEq | hgt
    · have := nat_gap_of_lt_of_mod_eq hlt hmod; omega
    · exact hEq
    · have := nat_gap_of_lt_of_mod_eq hgt hmod.symm; omega
  have ht_sub : t₁ = t₂ := Subtype.ext (Fin.ext ht_eq)
  subst ht_sub; congr 1; exact Fin.ext (by omega)

private lemma iIndepFun_curry_sigma {ι : Type*} {κ : ι → Type*} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {𝓧 : (i : ι) → κ i → Type*} [∀ i j, MeasurableSpace (𝓧 i j)]
    {X : (i : ι) → (j : κ i) → Ω → 𝓧 i j} (mX : ∀ i j, Measurable (X i j))
    (h : iIndepFun (fun (p : (i : ι) × κ i) ω ↦ X p.1 p.2 ω) P) :
    iIndepFun (fun i ω j ↦ X i j ω) P := by
  have := h.isProbabilityMeasure
  have h2 : ∀ i, iIndepFun (X i) P := fun i ↦
    h.precomp (g := Sigma.mk i) (fun _ _ heq ↦ eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  have hcomp : (MeasurableEquiv.piCurry 𝓧) ∘ (fun ω (p : (i : ι) × κ i) ↦ X p.1 p.2 ω) =
      fun ω i j ↦ X i j ω := by ext; simp [Sigma.curry]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), ← hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).mp h,
    Measure.infinitePi_map_piCurry (fun i j ↦ P.map (X i j))]
  congrm Measure.infinitePi fun i ↦ ?_
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).mp (h2 i)).symm

/-- Mutual independence of the `(τ + 1)`-step joint input-attack windows
`j ↦ (u (t - j), ξ (t - j))` across all indices `t : StrideIdx τ T r₀` in a fixed residue class
modulo `τ + 1`. -/
theorem iIndepFun_stride_pair_windows {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m τ T r₀ : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {ξ : ℕ → Ω → ℝ}
    (hu_meas : ∀ t < T, Measurable (u t)) (hξ_meas : ∀ t < T, Measurable (ξ t))
    (hu_indep : iIndepFun (fun i : Fin T ↦ u i.val) μ)
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ)
    (hξu : IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ) :
    iIndepFun (fun (t : StrideIdx τ T r₀) ω (j : Fin (τ + 1)) ↦
      (u (t.1.val - j.val) ω, ξ (t.1.val - j.val) ω)) μ := by
  have hflat := (iIndepFun_input_attack_pair hu_meas hξ_meas hu_indep hξ_indep hξu).precomp
    (strideIdx_lag_injective τ T r₀)
  exact iIndepFun_curry_sigma (𝓧 := fun _ _ ↦ EuclideanSpace ℝ (Fin m) × ℝ)
    (X := fun (t : StrideIdx τ T r₀) (j : Fin (τ + 1)) ω ↦
      (u (t.1.val - j.val) ω, ξ (t.1.val - j.val) ω))
    (fun _ _ ↦ (hu_meas _ (by omega)).prodMk (hξ_meas _ (by omega))) hflat

/-- Mutual independence of any family of measurable functionals `h t` applied to the disjoint
`(τ + 1)`-step input-attack windows `j ↦ (u (t - j), ξ (t - j))` across `t : StrideIdx τ T r₀`. -/
theorem iIndepFun_stride_windows {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m τ T r₀ : ℕ} {β : StrideIdx τ T r₀ → Type*} [∀ t, MeasurableSpace (β t)]
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {ξ : ℕ → Ω → ℝ}
    (hu_meas : ∀ t < T, Measurable (u t)) (hξ_meas : ∀ t < T, Measurable (ξ t))
    (hu_indep : iIndepFun (fun i : Fin T ↦ u i.val) μ)
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ)
    (hξu : IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ)
    {h : (t : StrideIdx τ T r₀) → (Fin (τ + 1) → EuclideanSpace ℝ (Fin m) × ℝ) → β t}
    (hh : ∀ t, Measurable (h t)) :
    iIndepFun (fun (t : StrideIdx τ T r₀) ω ↦
      h t (fun j : Fin (τ + 1) ↦ (u (t.1.val - j.val) ω, ξ (t.1.val - j.val) ω))) μ := by
  exact (iIndepFun_stride_pair_windows hu_meas hξ_meas hu_indep hξ_indep hξu).comp h hh

end AttackProbAndIndependence

/-! ### 2. Joint Non-Vacuity Witness -/

section NonVacuityWitness

private lemma exp_quarter_le_two : Real.exp ((1 : ℝ) / 4) ≤ 2 := by
  have h := Real.exp_bound (x := (1 : ℝ) / 4) (by norm_num) (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h; linarith [abs_le.mp h]

private lemma bounded_one_psi2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hbdd : ∀ ω, |X ω| ≤ 1) :
    MemOrliczPsi 2 X μ ∧ psiOrliczNorm 2 X μ ≤ 2 := by
  refine (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hX.aestronglyMeasurable two_pos).mpr ?_
  have hpt : ∀ ω, Real.exp ((X ω) ^ 2 / 2 ^ 2) ≤ 2 := fun ω ↦ by
    have hsq : (X ω) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) 2
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_quarter_le_two
  have hint : Integrable (fun ω ↦ Real.exp ((X ω) ^ 2 / 2 ^ 2)) μ :=
    (integrable_const (2 : ℝ)).mono'
      ((Real.continuous_exp.comp
        ((continuous_pow 2).div_const (2 ^ 2))).comp_aestronglyMeasurable hX.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
  exact ⟨hint, (integral_mono hint (integrable_const 2) hpt).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])⟩

private noncomputable def witnessAtomMeasure : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private lemma quarter_ennreal_eq_ofReal : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private instance instIsProbabilityMeasureWitnessAtomMeasure :
    IsProbabilityMeasure witnessAtomMeasure := ⟨by
  simp only [witnessAtomMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul]
  rw [quarter_ennreal_eq_ofReal, show (1 + 1 + 1 + 1 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num⟩

private lemma integral_witnessAtomMeasure (q : (Bool × Bool) → ℝ) :
    ∫ b, q b ∂witnessAtomMeasure =
      (1 / 4 : ℝ) * (q (true, true) + q (true, false) + q (false, true) + q (false, false)) := by
  have hq1 : Integrable q (Measure.dirac (true, true)) := integrable_dirac (by simp)
  have hq2 : Integrable q (Measure.dirac (true, false)) := integrable_dirac (by simp)
  have hq3 : Integrable q (Measure.dirac (false, true)) := integrable_dirac (by simp)
  have hq4 : Integrable q (Measure.dirac (false, false)) := integrable_dirac (by simp)
  dsimp only [witnessAtomMeasure]
  rw [integral_smul_measure, quarter_ennreal_eq_ofReal,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), smul_eq_mul,
    integral_add_measure ((hq1.add_measure hq2).add_measure hq3) hq4,
    integral_add_measure (hq1.add_measure hq2) hq3, integral_add_measure hq1 hq2]
  simp only [integral_dirac]

private abbrev WitnessSample (T : ℕ) : Type := (Fin T ⊕ Fin T) → Bool × Bool
private noncomputable abbrev witnessMeasure (T : ℕ) : Measure (WitnessSample T) :=
  Measure.pi (fun _ ↦ witnessAtomMeasure)
private noncomputable def witnessRad (b : Bool × Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ if b.1 then (1 : ℝ) else -1)
private def witnessBern (b : Bool × Bool) : ℝ := if b.1 && b.2 then 1 else 0
private def witnessZeroState (T : ℕ) : WitnessSample T → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
private noncomputable def witnessInput (T t : ℕ) (ω : WitnessSample T) : EuclideanSpace ℝ (Fin 1) :=
  if ht : t < T then witnessRad (ω (Sum.inl ⟨t, ht⟩)) else 0
private def witnessGate (T t : ℕ) (ω : WitnessSample T) : ℝ :=
  if ht : t < T then witnessBern (ω (Sum.inr ⟨t, ht⟩)) else 0
private noncomputable def witnessDisturbance (T t : ℕ) (ω : WitnessSample T) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ witnessGate T t ω)
private def witnessBasis : Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ :=
  fun i v ↦ (v.ofLp i).ofLp 0

private lemma witnessInput_eq_comp {T t : ℕ} (ht : t < T) :
    witnessInput T t = witnessRad ∘ fun ω : WitnessSample T ↦ ω (Sum.inl ⟨t, ht⟩) := by
  exact funext fun _ ↦ dite_eq_left ht

private lemma witnessGate_eq_comp {T t : ℕ} (ht : t < T) :
    witnessGate T t = witnessBern ∘ fun ω : WitnessSample T ↦ ω (Sum.inr ⟨t, ht⟩) := by
  exact funext fun _ ↦ dite_eq_left ht

private lemma measurable_witnessInput {T t : ℕ} (ht : t < T) : Measurable (witnessInput T t) := by
  exact witnessInput_eq_comp ht ▸ (measurable_of_finite witnessRad).comp (measurable_pi_apply _)

private lemma measurable_witnessGate {T t : ℕ} (ht : t < T) : Measurable (witnessGate T t) := by
  exact witnessGate_eq_comp ht ▸ (measurable_of_finite witnessBern).comp (measurable_pi_apply _)

private lemma measurable_witnessDisturbance {T t : ℕ} (ht : t < T) :
    Measurable (witnessDisturbance T t) := by
  exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦ measurable_witnessGate ht)

private lemma witness_inputs_and_basis (T : ℕ) :
    HasNormSubgaussianInputs (witnessMeasure T) Set.univ (witnessInput T) T 2 ∧
      IsExcitingBasis (witnessMeasure T) Set.univ witnessBasis (witnessInput T) T 1 1 := by
  have hcoord_indep :
      iIndepFun (fun (idx : Fin T ⊕ Fin T) (ω : WitnessSample T) ↦ ω idx) (witnessMeasure T) :=
    iIndepFun_pi (X := fun _ (b : Bool × Bool) ↦ b) fun _ ↦ measurable_id.aemeasurable
  have hu_indep : iIndepFun (fun i : Fin T ↦ witnessInput T i.val) (witnessMeasure T) :=
    ((hcoord_indep.precomp (g := fun i : Fin T ↦ Sum.inl i) Sum.inl_injective).comp
      (fun _ ↦ witnessRad) (fun _ ↦ measurable_of_finite witnessRad)).congr
      fun i ↦ ae_of_all _ fun ω ↦ (congrFun (witnessInput_eq_comp i.isLt) ω).symm
  have hInputs : HasNormSubgaussianInputs (witnessMeasure T) Set.univ (witnessInput T) T 2 := by
    refine ⟨two_pos, fun _ ht ↦ measurable_witnessInput ht, fun _ _ _ ↦ Set.mem_univ _,
      hu_indep, fun t ht ↦ bounded_one_psi2
        (continuous_norm.measurable.comp (measurable_witnessInput ht)) fun ω ↦ ?_⟩
    rw [congrFun (witnessInput_eq_comp ht) ω, PiLp.norm_eq_of_L2]
    simp only [Function.comp_apply, witnessRad, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs]; split_ifs <;> norm_num
  have hφ_lip : ∀ (i : Fin 2) (v v' : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))),
      |witnessBasis i v - witnessBasis i v'| ≤ 1 * ‖v - v'‖ := fun i v v' ↦ by
    rw [one_mul, show |witnessBasis i v - witnessBasis i v'| = ‖(v - v').ofLp i‖ by
      rw [PiLp.norm_eq_of_L2]; simp [witnessBasis, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]]
    refine le_of_sq_le_sq ?_ (norm_nonneg _); conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(v - v').ofLp j‖) (Finset.mem_univ i)
  have hu_mean : ∀ i : Fin T, ∫ ω, (witnessInput T i.val ω).ofLp 0 ∂witnessMeasure T = 0 :=
      fun i ↦ by
    let sgn : Bool × Bool → ℝ := fun b ↦ if b.1 then 1 else -1
    simp_rw [show ∀ ω : WitnessSample T, (witnessInput T i.val ω).ofLp 0 = sgn (ω (Sum.inl i)) from
      fun ω ↦ by simp [congrFun (witnessInput_eq_comp i.isLt) ω, witnessRad, sgn]]
    rw [← integral_map (measurable_pi_apply (Sum.inl i)).aemeasurable
      (measurable_of_finite sgn).aestronglyMeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin T ⊕ Fin T ↦ witnessAtomMeasure)
        (Sum.inl i)).map_eq, integral_witnessAtomMeasure]
    norm_num [sgn]
  have hu_sq : ∀ (i : Fin T) (ω : WitnessSample T), ((witnessInput T i.val ω).ofLp 0) ^ 2 = 1 :=
    fun i ω ↦ by
      simp only [congrFun (witnessInput_eq_comp i.isLt) ω, Function.comp_apply, witnessRad]
      split_ifs <;> norm_num
  refine ⟨hInputs, ⟨one_pos, one_pos,
    fun i ↦ ((EuclideanSpace.proj 0).continuous.comp (PiLp.continuous_apply 2 _ i)).measurable,
    fun _ ↦ rfl, fun i v v' _ _ ↦ hφ_lip i v v', fun t ht ↦ ?_⟩⟩
  have ht_ge : 1 ≤ t := (Finset.mem_Ico.mp ht).1
  have ht_lt : t < T := (Finset.mem_Ico.mp ht).2
  let proj0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.measurable
  have hgram_eq : secondMomentMatrix (witnessMeasure T)
      (fun ω ↦ basisMap witnessBasis (inputWindow (fun s ↦ witnessInput T s ω) 1 t)) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [secondMomentMatrix_apply]
    simp only [basisMap_ofLp, witnessBasis, inputWindow_ofLp]
    have hti : t - i.val < T := by omega
    have htj : t - j.val < T := by omega
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; simp_rw [← sq, hu_sq ⟨t - i.val, hti⟩]
      rw [integral_const, probReal_univ, one_smul]
    · rw [Matrix.one_apply_ne hij]
      have hne : (⟨t - i.val, hti⟩ : Fin T) ≠ ⟨t - j.val, htj⟩ := fun h ↦ by
        have h1 : t - i.val = t - j.val := congrArg Fin.val h; exact hij (Fin.ext (by omega))
      have hind : IndepFun (fun ω ↦ (witnessInput T (t - i.val) ω).ofLp 0)
          (fun ω ↦ (witnessInput T (t - j.val) ω).ofLp 0) (witnessMeasure T) :=
        (hu_indep.indepFun hne).comp proj0 proj0
      rw [hind.integral_fun_mul_eq_mul_integral
        (proj0.comp (measurable_witnessInput hti)).aestronglyMeasurable
        (proj0.comp (measurable_witnessInput htj)).aestronglyMeasurable,
        hu_mean ⟨t - i.val, hti⟩, zero_mul]
  rw [hgram_eq, one_pow, one_smul, sub_self]; exact Matrix.PosSemidef.zero

private lemma witness_hasNormSubgaussianDisturbances (T : ℕ) :
    HasNormSubgaussianDisturbances (witnessMeasure T) (witnessZeroState T) (witnessInput T)
      (witnessDisturbance T) T 2 := by
  refine ⟨two_pos, measurable_const, fun _ ht ↦ measurable_witnessDisturbance ht,
    bounded_one_psi2 (X := fun ω ↦ ‖witnessZeroState T ω‖)
      (continuous_norm.measurable.comp measurable_const) (fun _ ↦ by simp [witnessZeroState]),
    fun t ht ↦ ?_⟩
  have hm_le : ioSigmaAlgebra (witnessZeroState T) (witnessInput T) (witnessDisturbance T) t ≤ _ :=
    ioSigmaAlgebra_le measurable_const
      (fun _ hs ↦ measurable_witnessInput (lt_of_le_of_lt hs ht))
      (fun _ hs ↦ measurable_witnessDisturbance (lt_trans hs ht))
  have hw_bdd : ∀ ω, ‖witnessDisturbance T t ω‖ ≤ 1 := fun ω ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp only [witnessDisturbance, congrFun (witnessGate_eq_comp ht) ω, Function.comp_apply,
      witnessBern, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hpt : ∀ ω, Real.exp (‖witnessDisturbance T t ω‖ ^ 2 / 2 ^ 2) ≤ 2 := fun ω ↦ by
    have hsq : ‖witnessDisturbance T t ω‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hw_bdd ω)
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_quarter_le_two
  have hint :
      Integrable (fun ω ↦ Real.exp (‖witnessDisturbance T t ω‖ ^ 2 / 2 ^ 2)) (witnessMeasure T) :=
    (integrable_const (2 : ℝ)).mono'
      ((Real.continuous_exp.comp
        ((continuous_pow 2).div_const (2 ^ 2))).comp_aestronglyMeasurable
        (measurable_witnessDisturbance ht).norm.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
  exact ⟨hm_le, two_pos, (measurable_witnessDisturbance ht).norm.aestronglyMeasurable, hint,
    (condExp_mono hint (integrable_const 2) (ae_of_all _ hpt)).trans_eq
      (EventuallyEq.of_eq (condExp_const hm_le (2 : ℝ)))⟩

private lemma witness_hasBoundedAttackProb (T : ℕ) :
    HasBoundedAttackProb (witnessMeasure T) (witnessZeroState T) (witnessInput T)
      (witnessDisturbance T) 1 T (1 / 4) := by
  let coord : (Fin T ⊕ Fin T) → WitnessSample T → Bool × Bool := fun idx ω ↦ ω idx
  have hcoord_meas : ∀ idx, Measurable (coord idx) := measurable_pi_apply
  have hcoord_indep : iIndepFun coord (witnessMeasure T) :=
    iIndepFun_pi (X := fun _ (b : Bool × Bool) ↦ b) fun _ ↦ measurable_id.aemeasurable
  have hrad_meas : Measurable witnessRad := measurable_of_finite witnessRad
  have hbern_meas : Measurable witnessBern := measurable_of_finite witnessBern
  have hξ_indep : iIndepFun (fun i : Fin T ↦ witnessGate T i.val) (witnessMeasure T) :=
    ((hcoord_indep.precomp (g := fun i : Fin T ↦ Sum.inr i) Sum.inr_injective).comp
      (fun _ ↦ witnessBern) (fun _ ↦ hbern_meas)).congr
      fun i ↦ ae_of_all _ fun ω ↦ (congrFun (witnessGate_eq_comp i.isLt) ω).symm
  have hξu : IndepFun (fun ω (i : Fin T) ↦ witnessGate T i.val ω)
      (fun ω (i : Fin T) ↦ witnessInput T i.val ω) (witnessMeasure T) := by
    let S_ξ : Finset (Fin T ⊕ Fin T) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let S_u : Finset (Fin T ⊕ Fin T) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hfin := hcoord_indep.indepFun_finset S_ξ S_u
      (Finset.disjoint_left.mpr (by simp [S_ξ, S_u])) hcoord_meas
    have hgξ : Measurable (fun (q : S_ξ → Bool × Bool) (i : Fin T) ↦
        witnessBern (q ⟨Sum.inr i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)) :=
      Measurable.of_eval fun i : Fin T ↦ hbern_meas.comp
        (measurable_pi_apply (⟨Sum.inr i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : S_ξ))
    have hgu : Measurable (fun (q : S_u → Bool × Bool) (i : Fin T) ↦
        witnessRad (q ⟨Sum.inl i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)) :=
      Measurable.of_eval fun i : Fin T ↦ hrad_meas.comp
        (measurable_pi_apply (⟨Sum.inl i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : S_u))
    exact (hfin.comp hgξ hgu).congr
      (ae_of_all _ fun ω ↦ funext fun i ↦ (congrFun (witnessGate_eq_comp i.isLt) ω).symm)
      (ae_of_all _ fun ω ↦ funext fun i ↦ (congrFun (witnessInput_eq_comp i.isLt) ω).symm)
  have hξ_bern : ∀ t < T, (∀ ω, witnessGate T t ω = 0 ∨ witnessGate T t ω = 1) ∧
      (witnessMeasure T).real {ω | witnessGate T t ω = 1} = 1 / 4 := fun t ht ↦ by
    refine ⟨fun ω ↦ by
      simp only [congrFun (witnessGate_eq_comp ht) ω, Function.comp_apply, witnessBern]
      split_ifs <;> [right; left] <;> rfl, ?_⟩
    have hset : {ω : WitnessSample T | witnessGate T t ω = 1} =
        (coord (Sum.inr ⟨t, ht⟩)) ⁻¹' {(true, true)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        congrFun (witnessGate_eq_comp ht) ω, Function.comp_apply, witnessBern, coord]
      rcases ω (Sum.inr ⟨t, ht⟩) with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp
    have h_tt : witnessAtomMeasure {(true, true)} = 1 / 4 := by
      simp [witnessAtomMeasure, smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator]
    rw [hset, measureReal_def,
      ← Measure.map_apply (hcoord_meas (Sum.inr ⟨t, ht⟩)) (MeasurableSet.singleton (true, true)),
      (MeasureTheory.measurePreserving_eval (fun _ : Fin T ⊕ Fin T ↦ witnessAtomMeasure)
        (Sum.inr ⟨t, ht⟩)).map_eq, h_tt]
    norm_num
  have hξ_io : ∀ t < T, Indep (MeasurableSpace.comap (witnessGate T t) inferInstance)
      (ioSigmaAlgebra (witnessZeroState T) (witnessInput T) (witnessDisturbance T) t)
      (witnessMeasure T) := fun t ht ↦ by
    let S_t : Finset (Fin T ⊕ Fin T) := {Sum.inr ⟨t, ht⟩}
    let S_hist : Finset (Fin T ⊕ Fin T) :=
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter (fun i : Fin T ↦ i.val < t)).map ⟨Sum.inr, Sum.inr_injective⟩)
    have hdisj : Disjoint S_t S_hist := Finset.disjoint_singleton_left.mpr (by simp [S_hist])
    let hist : WitnessSample T → S_hist → Bool × Bool := fun ω idx ↦ coord idx.1 ω
    have hio_le : ioSigmaAlgebra (witnessZeroState T) (witnessInput T) (witnessDisturbance T) t ≤
        MeasurableSpace.comap hist inferInstance := by
      rw [ioSigmaAlgebra_def]
      refine sup_le (sup_le ?_ (iSup_le fun s ↦ ?_)) (iSup_le fun s ↦ ?_)
      · rw [show witnessZeroState T = (fun _ ↦ 0) ∘ hist from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_const.comap_le
      · by_cases hst : s.val < T
        · have hmem : Sum.inl ⟨s.val, hst⟩ ∈ S_hist :=
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨s.val, hst⟩, Finset.mem_univ _, rfl⟩)
          rw [show witnessInput T s.val = (fun q : S_hist → Bool × Bool ↦
              witnessRad (q ⟨Sum.inl ⟨s.val, hst⟩, hmem⟩)) ∘ hist from witnessInput_eq_comp hst,
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (hrad_meas.comp (measurable_pi_apply _)).comap_le
        · rw [show witnessInput T s.val = (fun _ ↦ 0) ∘ hist from
              funext fun _ ↦ dite_eq_right hst, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono measurable_const.comap_le
      · have hsT : s.val < T := lt_trans s.isLt ht
        have hmem : Sum.inr ⟨s.val, hsT⟩ ∈ S_hist :=
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨s.val, hsT⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩)
        rw [show witnessDisturbance T s.val = (fun q : S_hist → Bool × Bool ↦
              WithLp.toLp 2 (fun _ ↦ witnessBern (q ⟨Sum.inr ⟨s.val, hsT⟩, hmem⟩))) ∘ hist from
            funext fun ω ↦ by
              simp [witnessDisturbance, congrFun (witnessGate_eq_comp hsT) ω, hist, coord],
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono ((WithLp.measurable_toLp 2 _).comp
          (Measurable.of_eval fun _ ↦ hbern_meas.comp (measurable_pi_apply _))).comap_le
    refine indep_of_indep_of_le_right ?_ hio_le; rw [← IndepFun_iff_Indep]
    have hfin := (hcoord_indep.indepFun_finset S_t S_hist hdisj hcoord_meas).comp
      (hbern_meas.comp (measurable_pi_apply ⟨Sum.inr ⟨t, ht⟩, Finset.mem_singleton_self _⟩))
      measurable_id
    exact hfin.congr (ae_of_all _ fun ω ↦ (congrFun (witnessGate_eq_comp ht) ω).symm)
      EventuallyEq.rfl
  refine ⟨le_rfl, by norm_num, by norm_num,
    ⟨witnessGate T, fun _ ht ↦ measurable_witnessGate ht, hξ_bern, hξ_indep, hξu, hξ_io,
      fun _ _ _ h0 ↦ ?_⟩⟩
  ext i; simp [witnessDisturbance, h0]

/-- Joint non-vacuity witness: for every horizon `T ≥ 2`, there exist a finite probability space
`(Ω, μ)` with nonempty identification window `Finset.Ico 1 T`, a contractive linear input-output
model `(f, g)` on `ℝ¹`, a two-coordinate lag basis `φ` with memory `τ = 1`, i.i.d. Rademacher
inputs `u`, and nonzero `Bernoulli(1 / 4)`-gated disturbances `w` simultaneously satisfying
`IsContractiveIOModel`, `IsExcitingBasis`, `HasDirSubgaussianInputs`, `HasNormSubgaussianInputs`,
`HasDirSubgaussianDisturbances`, `HasNormSubgaussianDisturbances`, and `HasBoundedAttackProb`. -/
theorem exists_contractive_exciting_attacked_witness (T : ℕ) (hT : 2 ≤ T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (C L : ℝ),
      (Finset.Ico 1 T).Nonempty ∧
      IsContractiveIOModel Set.univ f g C L (1 / 2) ∧
      IsExcitingBasis μ Set.univ φ u T 1 1 ∧
      HasDirSubgaussianInputs μ Set.univ u T 2 ∧
      HasNormSubgaussianInputs μ Set.univ u T 2 ∧
      HasDirSubgaussianDisturbances μ x₀ u w T 2 ∧
      HasNormSubgaussianDisturbances μ x₀ u w T 2 ∧
      HasBoundedAttackProb μ x₀ u w 1 T (1 / 4) ∧
      (∃ ω, w 0 ω ≠ 0) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA_norm : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hv : (A.toEuclideanLin v).ofLp 0 = (1 / 2 : ℝ) * v.ofLp 0 := by
      simp [A, Matrix.mulVec, dotProduct]
    rw [LinearMap.coe_toContinuousLinearMap', hv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq (abs_nonneg _)]
  have hModel := isContractiveIOModel_linear_of_norm_le (U := Set.univ) (Set.mem_univ 0)
    A B B B (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hA_norm
  obtain ⟨hInputsNorm, hBasis⟩ := witness_inputs_and_basis T
  have hDistNorm := witness_hasNormSubgaussianDisturbances T
  have hw0_ne : ∃ ω : WitnessSample T, witnessDisturbance T 0 ω ≠ 0 := by
    refine ⟨fun _ ↦ (true, true), fun h0 ↦ ?_⟩
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    have h0lt : 0 < T := by omega
    simp [witnessDisturbance, congrFun (witnessGate_eq_comp h0lt) _, witnessBern] at hval
  exact ⟨WitnessSample T, inferInstance, witnessMeasure T, inferInstance,
    _, _, witnessBasis, witnessZeroState T, witnessInput T, witnessDisturbance T, _, _,
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hT⟩⟩, hModel, hBasis,
    hInputsNorm.to_hasDirSubgaussianInputs, hInputsNorm, hDistNorm.to_hasDirSubgaussianDisturbances,
    hDistNorm, witness_hasBoundedAttackProb T, hw0_ne⟩

end NonVacuityWitness

end Papers.arxiv_2505_11688

end
