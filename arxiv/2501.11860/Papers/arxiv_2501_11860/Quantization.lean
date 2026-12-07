module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Quantization, Empirical Distributions, and BD-QMAP Formulation

This module formalizes the foundational definitions, noise-model likelihood, and BD-QMAP /
BD-QMAP_b optimization objectives from Sections 1.3, 2, and 5.1 of
*Bayesian Despeckling of Structured Sources* (`arXiv:2501.11860v2`). The Section 5.1 finite-state
trellis decomposition and Viterbi dynamic programming optimality live in
`Papers.arxiv_2501_11860.ViterbiTrellis`.

## Main declarations

* `Papers.arxiv_2501_11860.quantize`, `quantizeVec`, `quantizedSet`,
  `finite_quantizedSet_Icc`: scalar and elementwise `b`-bit quantization `[x]_b = 2^{-b} ⌊2^b x⌋`
  and finiteness of quantized bounded intervals.
* `Papers.arxiv_2501_11860.windowSlice`, `empDist`, `sum_empDist_eq_one`,
  `empDist_one_eq`: `k`-th order empirical distribution `p̂^k(a^k | u^n)`.
* `Papers.arxiv_2501_11860.gaussianReal_div_scale`,
  `neg_log_gaussianPDFReal_prod_eq`: variance-invariance and conditional Gaussian negative
  log-likelihood for the multiplicative speckle channel `Y^n = X^n W^n`.
* `Papers.arxiv_2501_11860.qmapWeights`, `qmapRegularizer`, `bdqmapObj`,
  `bdqmapQuantizedObj`, `IsBdqmapMinimizer`, `IsBdqmapDiscreteMinimizer`,
  `bdqmapMinimizer_le_discreteMinimizer`, `nonvacuity_bdqmapMinimizer_le_discreteMinimizer`:
  BD-QMAP weights, quantized-regularized continuous objective, quantized-domain BD-QMAP_b
  objective and minimizers, Remark 1 suboptimality inequality, and joint non-vacuity witness.

## Source correspondence

* Section 1.3 (lines 215–228): `quantize`, `quantizedSet`, Eq. (1) (`empDist`).
* Section 2 (lines 237–264): Eq. (2) (`qmapWeights`, `qmapRegularizer`),
  Eq. (3) (`bdqmapQuantizedObj`, `bdqmapObj`, `IsBdqmapMinimizer`),
  conditional log-likelihood (`neg_log_gaussianPDFReal_prod_eq`).
* Section 5.1 (lines 910–916): `IsBdqmapDiscreteMinimizer`,
  `bdqmapMinimizer_le_discreteMinimizer` (Remark 1).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

/-! ### Scalar and vector b-bit quantization -/

/-- The `b`-bit uniform scalar quantizer `[x]_b = 2^{-b} ⌊2^b x⌋`. -/
@[expose] noncomputable def quantize (b : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(b : ℤ)) * (⌊(2 : ℝ) ^ b * x⌋ : ℝ)

/-- Definitional unfolding of `quantize`. -/
theorem quantize_def (b : ℕ) (x : ℝ) :
    quantize b x = (2 : ℝ) ^ (-(b : ℤ)) * (⌊(2 : ℝ) ^ b * x⌋ : ℝ) := rfl

@[simp, grind =]
theorem quantize_zero_bits (x : ℝ) : quantize 0 x = (⌊x⌋ : ℝ) := by
  simp [quantize_def]

/-- Quantization never exceeds its input: `[x]_b ≤ x`. -/
theorem quantize_le (b : ℕ) (x : ℝ) : quantize b x ≤ x := by
  rw [quantize_def, zpow_neg, zpow_natCast]
  have hfl : (⌊(2 : ℝ) ^ b * x⌋ : ℝ) ≤ (2 : ℝ) ^ b * x := Int.floor_le _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  calc ((2 : ℝ) ^ b)⁻¹ * (⌊(2 : ℝ) ^ b * x⌋ : ℝ)
      ≤ ((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ b * x) :=
        mul_le_mul_of_nonneg_left hfl (inv_nonneg.mpr h2.le)
    _ = x := inv_mul_cancel_left₀ h2.ne' x

/-- Upper quantization cell bound: `x < [x]_b + 2^{-b}`. -/
theorem lt_quantize_add (b : ℕ) (x : ℝ) : x < quantize b x + (2 : ℝ) ^ (-(b : ℤ)) := by
  rw [quantize_def, zpow_neg, zpow_natCast]
  have hfl : (2 : ℝ) ^ b * x < (⌊(2 : ℝ) ^ b * x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  calc x = ((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ b * x) := (inv_mul_cancel_left₀ h2.ne' x).symm
    _ < ((2 : ℝ) ^ b)⁻¹ * ((⌊(2 : ℝ) ^ b * x⌋ : ℝ) + 1) :=
        mul_lt_mul_of_pos_left hfl (inv_pos.mpr h2)
    _ = ((2 : ℝ) ^ b)⁻¹ * (⌊(2 : ℝ) ^ b * x⌋ : ℝ) + ((2 : ℝ) ^ b)⁻¹ := by ring

/-- Pointwise quantization error bound: `|x - [x]_b| < 2^{-b}`. -/
theorem abs_sub_quantize_lt (b : ℕ) (x : ℝ) :
    |x - quantize b x| < (2 : ℝ) ^ (-(b : ℤ)) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (quantize_le b x))]
  linarith [lt_quantize_add b x]

/-- Monotonicity of `b`-bit quantization. -/
theorem quantize_mono (b : ℕ) {x y : ℝ} (hxy : x ≤ y) : quantize b x ≤ quantize b y := by
  rw [quantize_def, quantize_def]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  exact mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity)))) h2

/-- Idempotence of `b`-bit quantization: `[[x]_b]_b = [x]_b`. -/
@[simp, grind =]
theorem quantize_idempotent (b : ℕ) (x : ℝ) : quantize b (quantize b x) = quantize b x := by
  rw [quantize_def (x := quantize b x)]
  have h2 : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero b two_ne_zero
  have hmul : (2 : ℝ) ^ b * quantize b x = (⌊(2 : ℝ) ^ b * x⌋ : ℝ) := by
    rw [quantize_def, zpow_neg, zpow_natCast, mul_inv_cancel_left₀ h2]
  rw [hmul, Int.floor_intCast, ← quantize_def]

/-- Explicit value of `quantize b x` on the half-open dyadic cell
`[k * 2^{-b}, (k + 1) * 2^{-b})`. -/
theorem quantize_eq_of_mem_Ico {b : ℕ} {k : ℤ} {x : ℝ}
    (hx1 : (k : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) ≤ x)
    (hx2 : x < ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) :
    quantize b x = (k : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hlo : (k : ℝ) ≤ (2 : ℝ) ^ b * x := by
    rw [zpow_neg, zpow_natCast] at hx1
    calc (k : ℝ) = (2 : ℝ) ^ b * ((k : ℝ) * ((2 : ℝ) ^ b)⁻¹) := by
          field_simp [h2.ne']
      _ ≤ (2 : ℝ) ^ b * x := mul_le_mul_of_nonneg_left hx1 h2.le
  have hhi : (2 : ℝ) ^ b * x < (k : ℝ) + 1 := by
    rw [zpow_neg, zpow_natCast] at hx2
    calc (2 : ℝ) ^ b * x
        < (2 : ℝ) ^ b * (((k + 1 : ℤ) : ℝ) * ((2 : ℝ) ^ b)⁻¹) :=
          mul_lt_mul_of_pos_left hx2 h2
      _ = (k : ℝ) + 1 := by push_cast; field_simp [h2.ne']
  rw [quantize_def, Int.floor_eq_iff.mpr ⟨hlo, hhi⟩]
  ring

/-- Elementwise `b`-bit quantization on `Fin n → ℝ`. -/
@[expose] noncomputable def quantizeVec (b : ℕ) {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ quantize b (x i)

/-- Definitional unfolding of `quantizeVec`. -/
theorem quantizeVec_def (b : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    quantizeVec b x = fun i ↦ quantize b (x i) := rfl

@[simp, grind =]
theorem quantizeVec_apply (b : ℕ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    quantizeVec b x i = quantize b (x i) := rfl

@[simp, grind =]
theorem quantizeVec_idempotent (b : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    quantizeVec b (quantizeVec b x) = quantizeVec b x := by
  ext i
  simp [quantizeVec_apply]

/-- The `b`-bit quantized alphabet `X_b = {[x]_b : x ∈ X}`. -/
@[expose] noncomputable def quantizedSet (b : ℕ) (S : Set ℝ) : Set ℝ :=
  quantize b '' S

/-- Definitional unfolding of `quantizedSet`. -/
theorem quantizedSet_def (b : ℕ) (S : Set ℝ) :
    quantizedSet b S = quantize b '' S := rfl

theorem mem_quantizedSet {b : ℕ} {S : Set ℝ} {y : ℝ} :
    y ∈ quantizedSet b S ↔ ∃ x ∈ S, quantize b x = y := Iff.rfl

theorem quantize_mem_quantizedSet {b : ℕ} {S : Set ℝ} {x : ℝ} (hx : x ∈ S) :
    quantize b x ∈ quantizedSet b S := ⟨x, hx, rfl⟩

/-- Every element of `quantizedSet b S` is a fixed point of `quantize b`. -/
theorem quantize_eq_self_of_mem_quantizedSet {b : ℕ} {S : Set ℝ} {y : ℝ}
    (hy : y ∈ quantizedSet b S) : quantize b y = y := by
  rcases hy with ⟨x, _, rfl⟩
  exact quantize_idempotent b x

/-- Any bounded closed interval `[xm, xM]` has finite `b`-bit quantized alphabet `X_b`. -/
theorem finite_quantizedSet_Icc (b : ℕ) (xm xM : ℝ) :
    (quantizedSet b (Set.Icc xm xM)).Finite := by
  let f : ℤ → ℝ := fun k ↦ (2 : ℝ) ^ (-(b : ℤ)) * (k : ℝ)
  have hsub : quantizedSet b (Set.Icc xm xM) ⊆
      f '' Set.Icc ⌊(2 : ℝ) ^ b * xm⌋ ⌊(2 : ℝ) ^ b * xM⌋ := by
    rintro y ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⌊(2 : ℝ) ^ b * x⌋, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, rfl⟩
    · exact mul_le_mul_of_nonneg_left hx1 (by positivity)
    · exact mul_le_mul_of_nonneg_left hx2 (by positivity)
  exact ((Set.finite_Icc _ _).image f).subset hsub

/-! ### k-th order empirical distribution -/

/-- Contiguous length-`k` window starting at position `i` inside a length-`n` sequence (`k ≤ n`). -/
@[expose] def windowSlice {α : Type*} {n k : ℕ} (hk : k ≤ n) (u : Fin n → α)
    (i : Fin (n - k + 1)) : Fin k → α :=
  fun j ↦ u ⟨i.1 + j.1, by omega⟩

/-- Definitional unfolding of `windowSlice`. -/
theorem windowSlice_def {α : Type*} {n k : ℕ} (hk : k ≤ n) (u : Fin n → α)
    (i : Fin (n - k + 1)) :
    windowSlice hk u i = fun j ↦ u ⟨i.1 + j.1, by omega⟩ := rfl

@[simp, grind =]
theorem windowSlice_apply {α : Type*} {n k : ℕ} (hk : k ≤ n) (u : Fin n → α)
    (i : Fin (n - k + 1)) (j : Fin k) :
    windowSlice hk u i j = u ⟨i.1 + j.1, by omega⟩ := rfl

/-- The `k`-th order empirical distribution `p̂^k(a^k | u^n)` for `1 ≤ k ≤ n`. -/
@[expose] noncomputable def empDist {α : Type*} {n : ℕ} (k : ℕ) (a : Fin k → α) (u : Fin n → α) :
    ℝ := by
  classical
  exact if hk : 1 ≤ k ∧ k ≤ n then
    ((Finset.univ.filter fun i : Fin (n - k + 1) ↦ windowSlice hk.2 u i = a).card : ℝ) /
      ((n - k + 1 : ℕ) : ℝ)
  else 0

/-- Definitional unfolding of `empDist`. -/
theorem empDist_def {α : Type*} {n : ℕ} (k : ℕ) (a : Fin k → α) (u : Fin n → α) :
    empDist k a u = by
      classical
      exact if hk : 1 ≤ k ∧ k ≤ n then
        ((Finset.univ.filter fun i : Fin (n - k + 1) ↦ windowSlice hk.2 u i = a).card : ℝ) /
          ((n - k + 1 : ℕ) : ℝ)
      else 0 := rfl

theorem empDist_of_pos_le {α : Type*} {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n)
    (a : Fin k → α) (u : Fin n → α) :
    empDist k a u = by
      classical
      exact ((Finset.univ.filter fun i : Fin (n - k + 1) ↦ windowSlice hk2 u i = a).card : ℝ) /
        ((n - k + 1 : ℕ) : ℝ) := by
  classical
  have hk : 1 ≤ k ∧ k ≤ n := ⟨hk1, hk2⟩
  rw [empDist_def]
  simp only [hk]
  congr 2

/-- Empirical probabilities are nonnegative. -/
theorem empDist_nonneg {α : Type*} {n : ℕ} (k : ℕ) (a : Fin k → α) (u : Fin n → α) :
    0 ≤ empDist k a u := by
  classical
  rw [empDist_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Empirical probabilities are at most `1`. -/
theorem empDist_le_one {α : Type*} {n : ℕ} (k : ℕ) (a : Fin k → α) (u : Fin n → α) :
    empDist k a u ≤ 1 := by
  classical
  rw [empDist_def]
  split_ifs with hk
  · have hcard : (Finset.univ.filter fun i : Fin (n - k + 1) ↦
        windowSlice hk.2 u i = a).card ≤ n - k + 1 := by
      simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin (n - k + 1))) _)
    have hpos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    exact_mod_cast hcard
  · exact zero_le_one

/-- For any finite alphabet and `1 ≤ k ≤ n`, the `k`-th order empirical distribution sums to `1`. -/
theorem sum_empDist_eq_one {α : Type*} [Fintype α] {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n)
    (u : Fin n → α) :
    ∑ a : Fin k → α, empDist k a u = 1 := by
  classical
  have h1 : ∀ a : Fin k → α, empDist k a u =
      ((Finset.univ.filter fun i : Fin (n - k + 1) ↦ windowSlice hk2 u i = a).card : ℝ) /
        ((n - k + 1 : ℕ) : ℝ) := fun a ↦ empDist_of_pos_le hk1 hk2 a u
  simp_rw [h1, ← Finset.sum_div, Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (n - k + 1),
      (∑ x : Fin k → α, ((if windowSlice hk2 u i = x then 1 else 0 : ℕ) : ℝ)) = 1 := by
    intro i
    simp
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hne : ((n - k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact div_self hne

/-- First-order empirical distribution formula `p̂^1(a | u^n) = (1 / n) ∑_i 1_{u_i = a}`. -/
theorem empDist_one_eq {α : Type*} {n : ℕ} (hn : 1 ≤ n) (a : α) (u : Fin n → α) :
    empDist 1 (fun _ ↦ a) u =
      by
        classical
        exact ((Finset.univ.filter fun i : Fin n ↦ u i = a).card : ℝ) / (n : ℝ) := by
  classical
  rw [empDist_of_pos_le le_rfl hn]
  let e : Fin (n - 1 + 1) ≃ Fin n := (Fin.castOrderIso (by omega)).toEquiv
  have hcard :
      (Finset.univ.filter fun i : Fin (n - 1 + 1) ↦ windowSlice hn u i = fun _ ↦ a).card =
        (Finset.univ.filter fun i : Fin n ↦ u i = a).card := by
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h0 := congrFun hi ⟨0, Nat.zero_lt_one⟩
      have hfin : (⟨i.1 + 0, by omega⟩ : Fin n) = e i := by
        ext
        simp [e]
      rw [windowSlice_apply, hfin] at h0
      exact h0
    · intro i₁ _ i₂ _ h
      exact e.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply i⟩
      ext j
      fin_cases j
      simp only [windowSlice_apply, add_zero]
      have hfin : (⟨(e.symm i).1, by omega⟩ : Fin n) = i := by
        ext
        exact congrArg Fin.val (e.apply_symm_apply i)
      rw [hfin]
      exact hi
  rw [hcard, show n - 1 + 1 = n by omega]

/-! ### Multiplicative Gaussian speckle channel and log-likelihood -/

/-- Variance-normalization invariance of the multiplicative Gaussian speckle channel:
rescaling `W ~ N(0, σ_w^2)` (`σ_w^2 > 0`) by `1 / σ_w` produces a standard normal `N(0, 1)`. -/
theorem gaussianReal_div_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hW : HasLaw W (gaussianReal 0 v) P) :
    HasLaw (fun ω ↦ W ω / √(v : ℝ)) (gaussianReal 0 1) P := by
  have hmul := gaussianReal_const_mul hW (√(v : ℝ))⁻¹
  have hvar : NNReal.mk ((√(v : ℝ))⁻¹ ^ 2) (sq_nonneg _) * v = 1 := by
    ext
    simp [inv_pow, Real.sq_sqrt v.coe_nonneg, (NNReal.coe_pos.mpr hv).ne']
  have hzero : (√(v : ℝ))⁻¹ * (0 : ℝ) = 0 := mul_zero _
  rw [hzero, hvar] at hmul
  simpa only [div_eq_inv_mul] using hmul

/-- Conditional law of the multiplicative speckle observations `Y^n | (X^n = x^n)` under
`Y_i = x_i W_i` with independent `W_i ~ N(0, 1)`:
`Y^n | (X^n = x^n) ~ N(0, diag(x^2))` (`main.tex:259`). -/
theorem hasLaw_mul_stdGaussian_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {W : Fin n → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ i, HasLaw (W i) (gaussianReal 0 1) P) (x : Fin n → ℝ) :
    HasLaw (fun ω i ↦ x i * W i ω)
      (Measure.pi fun i : Fin n ↦ gaussianReal 0 (Real.toNNReal (x i ^ 2))) P := by
  have hlaw_coord : ∀ i : Fin n,
      HasLaw (fun ω ↦ x i * W i ω) (gaussianReal 0 (Real.toNNReal (x i ^ 2))) P := by
    intro i
    have hmul := gaussianReal_const_mul (hW_law i) (x i)
    have hvar : NNReal.mk (x i ^ 2) (sq_nonneg (x i)) * (1 : ℝ≥0) = Real.toNNReal (x i ^ 2) := by
      ext
      simp [Real.coe_toNNReal _ (sq_nonneg (x i))]
    have hzero : x i * (0 : ℝ) = 0 := mul_zero (x i)
    rwa [hzero, hvar] at hmul
  exact (hW_indep.comp (fun i z ↦ x i * z) fun _ ↦ by fun_prop).hasLaw_pi hlaw_coord

/-- Conditional negative log-likelihood of `Y^n | (X^n = x^n)` under `Y_i = X_i W_i`,
`W_i ~ N(0, 1)`:
`-log p(y^n | x^n) = (1 / 2) ∑_i (log (x_i^2) + y_i^2 / x_i^2) + (n / 2) log (2 π)`. -/
theorem neg_log_gaussianPDFReal_prod_eq {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, x i ≠ 0) :
    -(∑ i : Fin n, Real.log (gaussianPDFReal 0 (Real.toNNReal (x i ^ 2)) (y i))) =
      (1 / 2 : ℝ) * ∑ i : Fin n, (Real.log (x i ^ 2) + y i ^ 2 / x i ^ 2) +
        (n : ℝ) / 2 * Real.log (2 * Real.pi) := by
  have hterm : ∀ i : Fin n,
      -Real.log (gaussianPDFReal 0 (Real.toNNReal (x i ^ 2)) (y i)) =
        (1 / 2 : ℝ) * (Real.log (x i ^ 2) + y i ^ 2 / x i ^ 2 + Real.log (2 * Real.pi)) := by
    intro i
    have hx2 : 0 < x i ^ 2 := sq_pos_of_ne_zero (hx i)
    have hpi2 : 0 < 2 * Real.pi * x i ^ 2 := by positivity
    rw [gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal _ hx2.le,
      Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr hpi2)) (Real.exp_ne_zero _),
      Real.log_inv, Real.log_sqrt hpi2.le, Real.log_exp,
      Real.log_mul (by positivity) hx2.ne']
    ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

/-! ### BD-QMAP and BD-QMAP_b optimization objectives -/

/-- Learned `k`-th order quantized source weights `w_{a^k} = -log P([X^k]_b = a^k)`, guarded on
`1 ≤ k`, `1 ≤ b`, and strictly positive cell probability `0 < μ.real {...}`. -/
@[expose] noncomputable def qmapWeights {n : ℕ} (μ : Measure (Fin n → ℝ)) (k b : ℕ) (hk : k ≤ n)
    (a : Fin k → ℝ) : ℝ := by
  classical
  exact if 1 ≤ k ∧ 1 ≤ b ∧
      0 < μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a} then
    -Real.log
      (μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a})
  else 0

/-- Definitional unfolding of `qmapWeights`. -/
theorem qmapWeights_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (k b : ℕ) (hk : k ≤ n)
    (a : Fin k → ℝ) :
    qmapWeights μ k b hk a = by
      classical
      exact if 1 ≤ k ∧ 1 ≤ b ∧
          0 < μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a}
        then -Real.log
          (μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a})
        else 0 := rfl

/-- Evaluation of `qmapWeights` on an in-domain positive-probability quantized cell. -/
theorem qmapWeights_eq {n : ℕ} (μ : Measure (Fin n → ℝ)) {k b : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hb : 1 ≤ b) {a : Fin k → ℝ}
    (hpos : 0 < μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a}) :
    qmapWeights μ k b hk a =
      -Real.log
        (μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a}) := by
  classical
  rw [qmapWeights_def]
  simp only [hk1, hb, hpos, and_self, ↓reduceIte]

/-- For any probability measure `μ`, `qmapWeights` is nonnegative on every positive-mass cell. -/
theorem qmapWeights_nonneg {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {k b : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hb : 1 ≤ b) {a : Fin k → ℝ}
    (hpos : 0 < μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a}) :
    0 ≤ qmapWeights μ k b hk a := by
  rw [qmapWeights_eq μ hk1 hk hb hpos, neg_nonneg]
  exact Real.log_nonpos hpos.le measureReal_le_one

/-- On any cell with probability strictly between `0` and `1`, `qmapWeights` is strictly positive
(`w_{a^k} > 0`, `main.tex:242`). -/
theorem qmapWeights_pos {n : ℕ} (μ : Measure (Fin n → ℝ)) {k b : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hb : 1 ≤ b) {a : Fin k → ℝ}
    (hpos : 0 < μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a})
    (hlt : μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a} < 1) :
    0 < qmapWeights μ k b hk a := by
  rw [qmapWeights_eq μ hk1 hk hb hpos, neg_pos]
  exact Real.log_neg hpos hlt

/-- The BD-QMAP sequence regularizer `c_w(u^n) = ∑_{a^k ∈ S} w_{a^k} p̂^k(a^k | u^n)`. -/
@[expose] noncomputable def qmapRegularizer {n k : ℕ} (S : Finset (Fin k → ℝ))
    (w : (Fin k → ℝ) → ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ a ∈ S, w a * empDist k a u

/-- Definitional unfolding of `qmapRegularizer`. -/
theorem qmapRegularizer_def {n k : ℕ} (S : Finset (Fin k → ℝ))
    (w : (Fin k → ℝ) → ℝ) (u : Fin n → ℝ) :
    qmapRegularizer S w u = ∑ a ∈ S, w a * empDist k a u := rfl

theorem qmapRegularizer_nonneg {n k : ℕ} (S : Finset (Fin k → ℝ))
    {w : (Fin k → ℝ) → ℝ} (hw : ∀ a ∈ S, 0 ≤ w a) (u : Fin n → ℝ) :
    0 ≤ qmapRegularizer S w u :=
  Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw a ha) (empDist_nonneg k a u)

/-- Unquantized-regularizer BD-QMAP objective expression
`(1 / n) ∑_{i=1}^n (log (u_i^2) + Y_i^2 / u_i^2) + (λ / b) c_w(u^n)`, guarded on `1 ≤ n`,
`1 ≤ b`, and `∀ i, u i ≠ 0` (agreeing with `bdqmapQuantizedObj` on quantized sequences). -/
@[expose]
noncomputable def bdqmapObj {n k : ℕ} (S : Finset (Fin k → ℝ)) (b : ℕ) (lam : ℝ)
    (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) : ℝ := by
  classical
  exact if 1 ≤ n ∧ 1 ≤ b ∧ (∀ i, u i ≠ 0) then
    (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2) +
      (lam / (b : ℝ)) * qmapRegularizer S w u
  else 0

/-- Definitional unfolding of `bdqmapObj`. -/
theorem bdqmapObj_def {n k : ℕ} (S : Finset (Fin k → ℝ)) (b : ℕ) (lam : ℝ)
    (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) :
    bdqmapObj S b lam w y u = by
      classical
      exact if 1 ≤ n ∧ 1 ≤ b ∧ (∀ i, u i ≠ 0) then
        (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2) +
          (lam / (b : ℝ)) * qmapRegularizer S w u
      else 0 := rfl

/-- Evaluation of `bdqmapObj` on valid positive-dimension, positive-precision, nonzero vectors. -/
theorem bdqmapObj_eq {n k : ℕ} (S : Finset (Fin k → ℝ)) (b : ℕ) (lam : ℝ)
    (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hu : ∀ i, u i ≠ 0) :
    bdqmapObj S b lam w y u =
      (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2) +
        (lam / (b : ℝ)) * qmapRegularizer S w u := by
  classical
  rw [bdqmapObj_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hn, hb, hu⟩)

/-- The BD-QMAP objective (Eq. (3), `main.tex:256, 264`) evaluating
`c_w([u^n]_b)` on the `b`-bit quantized representation of candidate `u^n`, guarded on `1 ≤ n`,
`1 ≤ b`, and `∀ i, u i ≠ 0`. -/
@[expose]
noncomputable def bdqmapQuantizedObj {n k : ℕ} (S : Finset (Fin k → ℝ)) (b : ℕ) (lam : ℝ)
    (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) : ℝ := by
  classical
  exact if 1 ≤ n ∧ 1 ≤ b ∧ (∀ i, u i ≠ 0) then
    (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2) +
      (lam / (b : ℝ)) * qmapRegularizer S w (quantizeVec b u)
  else 0

/-- Definitional unfolding of `bdqmapQuantizedObj`. -/
theorem bdqmapQuantizedObj_def {n k : ℕ} (S : Finset (Fin k → ℝ)) (b : ℕ) (lam : ℝ)
    (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) :
    bdqmapQuantizedObj S b lam w y u = by
      classical
      exact if 1 ≤ n ∧ 1 ≤ b ∧ (∀ i, u i ≠ 0) then
        (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2) +
          (lam / (b : ℝ)) * qmapRegularizer S w (quantizeVec b u)
      else 0 := rfl

/-- Evaluation of `bdqmapQuantizedObj` on valid positive-dimension, positive-precision, nonzero
vectors. -/
theorem bdqmapQuantizedObj_eq {n k : ℕ} (S : Finset (Fin k → ℝ)) (b : ℕ) (lam : ℝ)
    (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hu : ∀ i, u i ≠ 0) :
    bdqmapQuantizedObj S b lam w y u =
      (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2) +
        (lam / (b : ℝ)) * qmapRegularizer S w (quantizeVec b u) := by
  classical
  rw [bdqmapQuantizedObj_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hn, hb, hu⟩)

/-- On `b`-bit quantized sequences (`[u_i]_b = u_i`), `bdqmapQuantizedObj` coincides with
`bdqmapObj`. -/
theorem bdqmapQuantizedObj_eq_bdqmapObj_of_quantized {n k : ℕ} (S : Finset (Fin k → ℝ)) (b : ℕ)
    (lam : ℝ) (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hu0 : ∀ i, u i ≠ 0) (huq : ∀ i, quantize b (u i) = u i) :
    bdqmapQuantizedObj S b lam w y u = bdqmapObj S b lam w y u := by
  rw [bdqmapQuantizedObj_eq S b lam w y u hn hb hu0, bdqmapObj_eq S b lam w y u hn hb hu0]
  have hvec : quantizeVec b u = u := funext huq
  rw [hvec]

/-- Predicate asserting that `u` minimizes the BD-QMAP objective `bdqmapQuantizedObj` over valid
continuous domain `X^n` (`1 ≤ n`, `1 ≤ k ≤ n`, `1 ≤ b`, `0 ∉ X`, positive weights `w`). -/
@[expose]
def IsBdqmapMinimizer {n k : ℕ} (X : Set ℝ) (S : Finset (Fin k → ℝ)) (b : ℕ) (lam : ℝ)
    (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) : Prop :=
  1 ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧ 1 ≤ b ∧ (0 : ℝ) ∉ X ∧ (∀ a ∈ S, 0 < w a) ∧
    (∀ i, u i ∈ X) ∧
    ∀ v : Fin n → ℝ, (∀ i, v i ∈ X) →
      bdqmapQuantizedObj S b lam w y u ≤ bdqmapQuantizedObj S b lam w y v

theorem isBdqmapMinimizer_iff {n k : ℕ} (X : Set ℝ) (S : Finset (Fin k → ℝ)) (b : ℕ) (lam : ℝ)
    (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) :
    IsBdqmapMinimizer X S b lam w y u ↔
      1 ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧ 1 ≤ b ∧ (0 : ℝ) ∉ X ∧ (∀ a ∈ S, 0 < w a) ∧
        (∀ i, u i ∈ X) ∧
        ∀ v : Fin n → ℝ, (∀ i, v i ∈ X) →
          bdqmapQuantizedObj S b lam w y u ≤ bdqmapQuantizedObj S b lam w y v :=
  Iff.rfl

/-- Predicate asserting that `u` minimizes the discrete BD-QMAP_b objective over quantized alphabet
`Xb^n` (`1 ≤ n`, `1 ≤ k ≤ n`, `1 ≤ b`, `0 ∉ Xb`, `∀ x ∈ Xb, [x]_b = x`, positive weights `w`). -/
@[expose]
def IsBdqmapDiscreteMinimizer {n k : ℕ} (Xb : Finset ℝ) (S : Finset (Fin k → ℝ)) (b : ℕ)
    (lam : ℝ) (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) : Prop :=
  1 ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧ 1 ≤ b ∧ (0 : ℝ) ∉ Xb ∧
    (∀ x ∈ Xb, quantize b x = x) ∧ (∀ a ∈ S, 0 < w a) ∧ (∀ i, u i ∈ Xb) ∧
    ∀ v : Fin n → ℝ, (∀ i, v i ∈ Xb) →
      bdqmapQuantizedObj S b lam w y u ≤ bdqmapQuantizedObj S b lam w y v

theorem isBdqmapDiscreteMinimizer_iff {n k : ℕ} (Xb : Finset ℝ) (S : Finset (Fin k → ℝ))
    (b : ℕ) (lam : ℝ) (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) :
    IsBdqmapDiscreteMinimizer Xb S b lam w y u ↔
      1 ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧ 1 ≤ b ∧ (0 : ℝ) ∉ Xb ∧
        (∀ x ∈ Xb, quantize b x = x) ∧ (∀ a ∈ S, 0 < w a) ∧ (∀ i, u i ∈ Xb) ∧
        ∀ v : Fin n → ℝ, (∀ i, v i ∈ Xb) →
          bdqmapQuantizedObj S b lam w y u ≤ bdqmapQuantizedObj S b lam w y v :=
  Iff.rfl

/-- Under `∀ x ∈ Xb, quantize b x = x` and the domain guards, `IsBdqmapDiscreteMinimizer` is
equivalent to minimizing `bdqmapObj` over `Xb^n`. -/
theorem isBdqmapDiscreteMinimizer_iff_bdqmapObj {n k : ℕ} (Xb : Finset ℝ)
    (S : Finset (Fin k → ℝ)) (b : ℕ) (lam : ℝ) (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ)
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n) (hb : 1 ≤ b) (hXb0 : (0 : ℝ) ∉ Xb)
    (hXbq : ∀ x ∈ Xb, quantize b x = x) (hw : ∀ a ∈ S, 0 < w a) :
    IsBdqmapDiscreteMinimizer Xb S b lam w y u ↔
      (∀ i, u i ∈ Xb) ∧
        ∀ v : Fin n → ℝ, (∀ i, v i ∈ Xb) → bdqmapObj S b lam w y u ≤ bdqmapObj S b lam w y v := by
  rw [isBdqmapDiscreteMinimizer_iff]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hu, hmin⟩
    refine ⟨hu, fun v hv ↦ ?_⟩
    have hu0 : ∀ i, u i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hu i) hXb0
    have hv0 : ∀ i, v i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hv i) hXb0
    rw [← bdqmapQuantizedObj_eq_bdqmapObj_of_quantized S b lam w y u hn hb hu0
        (fun i ↦ hXbq _ (hu i)),
      ← bdqmapQuantizedObj_eq_bdqmapObj_of_quantized S b lam w y v hn hb hv0
        (fun i ↦ hXbq _ (hv i))]
    exact hmin v hv
  · rintro ⟨hu, hmin⟩
    refine ⟨hn, hk1, hk2, hb, hXb0, hXbq, hw, hu, fun v hv ↦ ?_⟩
    have hu0 : ∀ i, u i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hu i) hXb0
    have hv0 : ∀ i, v i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hv i) hXb0
    rw [bdqmapQuantizedObj_eq_bdqmapObj_of_quantized S b lam w y u hn hb hu0
        (fun i ↦ hXbq _ (hu i)),
      bdqmapQuantizedObj_eq_bdqmapObj_of_quantized S b lam w y v hn hb hv0
        (fun i ↦ hXbq _ (hv i))]
    exact hmin v hv

/-- Remark 1 (`main.tex:277`): restricting the BD-QMAP search domain from `X^n` to the
`b`-bit quantized subset `Xb^n ⊆ X^n` is suboptimal (`J(uOpt) ≤ J(uDisc)`). -/
theorem bdqmapMinimizer_le_discreteMinimizer {n k : ℕ} {X : Set ℝ} {Xb : Finset ℝ}
    (hSub : (Xb : Set ℝ) ⊆ X) {S : Finset (Fin k → ℝ)} {b : ℕ} {lam : ℝ}
    {w : (Fin k → ℝ) → ℝ} {y uOpt uDisc : Fin n → ℝ}
    (hOpt : IsBdqmapMinimizer X S b lam w y uOpt)
    (hDisc : IsBdqmapDiscreteMinimizer Xb S b lam w y uDisc) :
    bdqmapQuantizedObj S b lam w y uOpt ≤ bdqmapQuantizedObj S b lam w y uDisc :=
  hOpt.2.2.2.2.2.2.2 uDisc fun i ↦ hSub (hDisc.2.2.2.2.2.2.2.1 i)

/-- **Joint Non-Vacuity of `IsBdqmapMinimizer`, `IsBdqmapDiscreteMinimizer`, and
`bdqmapMinimizer_le_discreteMinimizer`**: on `n = 2`, `k = 1`, `b = 1`, `X = [1, 2]`,
`Xb = {1, 3/2}`, `S = {![1], ![3/2]}`, `λ = 0`, unit weights `w = const 1`, and observation
`y = ![7/4, 7/4]`, `uOpt = ![7/4, 7/4]` is a genuine continuous minimizer (`IsBdqmapMinimizer`),
`uDisc = ![3/2, 3/2]` is a genuine discrete minimizer (`IsBdqmapDiscreteMinimizer`), and
`bdqmapMinimizer_le_discreteMinimizer` yields a strict gap `J(uOpt) < J(uDisc)`. -/
theorem nonvacuity_bdqmapMinimizer_le_discreteMinimizer :
    let X : Set ℝ := Set.Icc (1 : ℝ) 2
    let Xb : Finset ℝ := {1, 3 / 2}
    let S : Finset (Fin 1 → ℝ) := {fun _ ↦ 1, fun _ ↦ 3 / 2}
    let w : (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
    let y : Fin 2 → ℝ := ![7 / 4, 7 / 4]
    let uOpt : Fin 2 → ℝ := ![7 / 4, 7 / 4]
    let uDisc : Fin 2 → ℝ := ![3 / 2, 3 / 2]
    (Xb : Set ℝ) ⊆ X ∧
      IsBdqmapMinimizer X S 1 0 w y uOpt ∧
      IsBdqmapDiscreteMinimizer Xb S 1 0 w y uDisc ∧
      bdqmapQuantizedObj S 1 0 w y uOpt < bdqmapQuantizedObj S 1 0 w y uDisc := by
  intro X Xb S w y uOpt uDisc
  have hSub : (Xb : Set ℝ) ⊆ X := by
    intro x hx
    simp only [Xb, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hX0 : (0 : ℝ) ∉ X := fun h ↦ by linarith [h.1]
  have hXb0 : (0 : ℝ) ∉ Xb := fun h ↦ hX0 (hSub h)
  have hXbq : ∀ x ∈ Xb, quantize 1 x = x := by
    intro x hx
    simp only [Xb, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have h := quantize_eq_of_mem_Ico (b := 1) (k := 2) (x := 1) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := quantize_eq_of_mem_Ico (b := 1) (k := 3) (x := 3 / 2)
        (by norm_num) (by norm_num)
      norm_num at h
      exact h
  have hw : ∀ a ∈ S, 0 < w a := fun _ _ ↦ by norm_num [w]
  have hlog_ge : ∀ a : ℝ, 0 < a →
      Real.log ((7 / 4 : ℝ) ^ 2) + 1 ≤ Real.log (a ^ 2) + (7 / 4 : ℝ) ^ 2 / a ^ 2 := by
    intro a ha
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos (sq_pos_of_pos ha) (by norm_num :
      (0 : ℝ) < (7 / 4 : ℝ) ^ 2))
    rw [Real.log_div (sq_pos_of_pos ha).ne' (by norm_num), inv_div] at hlog
    linarith
  have hobj_lam0 : ∀ u : Fin 2 → ℝ, (∀ i, u i ≠ 0) →
      bdqmapQuantizedObj S 1 0 w y u =
        (1 / 2 : ℝ) * ((Real.log (u 0 ^ 2) + (7 / 4 : ℝ) ^ 2 / u 0 ^ 2) +
          (Real.log (u 1 ^ 2) + (7 / 4 : ℝ) ^ 2 / u 1 ^ 2)) := by
    intro u hu
    rw [bdqmapQuantizedObj_eq S 1 0 w y u (by omega) le_rfl hu, Fin.sum_univ_two]
    simp [y]
  have huOpt_mem : ∀ i, uOpt i ∈ X := fun i ↦ by
    fin_cases i <;> exact ⟨by dsimp [uOpt]; norm_num, by dsimp [uOpt]; norm_num⟩
  have hOpt : IsBdqmapMinimizer X S 1 0 w y uOpt := by
    refine ⟨by omega, le_rfl, by omega, le_rfl, hX0, hw, huOpt_mem, fun v hv ↦ ?_⟩
    have hv0 : ∀ i, v i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hv i) hX0
    have hvpos : ∀ i, 0 < v i := fun i ↦ lt_of_lt_of_le (by norm_num) (hv i).1
    rw [hobj_lam0 uOpt (fun i ↦ ne_of_mem_of_not_mem (huOpt_mem i) hX0), hobj_lam0 v hv0]
    have heq : Real.log (uOpt 0 ^ 2) + (7 / 4 : ℝ) ^ 2 / uOpt 0 ^ 2 =
        Real.log ((7 / 4 : ℝ) ^ 2) + 1 := by
      dsimp only [uOpt]
      norm_num
    have heq1 : Real.log (uOpt 1 ^ 2) + (7 / 4 : ℝ) ^ 2 / uOpt 1 ^ 2 =
        Real.log ((7 / 4 : ℝ) ^ 2) + 1 := by
      dsimp only [uOpt]
      norm_num
    rw [heq, heq1]
    linarith [hlog_ge (v 0) (hvpos 0), hlog_ge (v 1) (hvpos 1)]
  have huDisc_mem : ∀ i, uDisc i ∈ Xb := fun i ↦ by fin_cases i <;> simp [uDisc, Xb]
  have hDisc : IsBdqmapDiscreteMinimizer Xb S 1 0 w y uDisc := by
    refine ⟨by omega, le_rfl, by omega, le_rfl, hXb0, hXbq, hw, huDisc_mem, fun v hv ↦ ?_⟩
    have hv0 : ∀ i, v i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hv i) hXb0
    rw [hobj_lam0 uDisc (fun i ↦ ne_of_mem_of_not_mem (huDisc_mem i) hXb0), hobj_lam0 v hv0]
    have hpt : ∀ x ∈ Xb,
        Real.log ((3 / 2 : ℝ) ^ 2) + (7 / 4 : ℝ) ^ 2 / (3 / 2 : ℝ) ^ 2 ≤
          Real.log (x ^ 2) + (7 / 4 : ℝ) ^ 2 / x ^ 2 := by
      intro x hx
      simp only [Xb, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · norm_num
        have h1 : Real.log (9 / 4 : ℝ) < 5 / 4 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 4) (by norm_num)
          linarith
        linarith
      · exact le_rfl
    have heq0 : uDisc 0 = 3 / 2 := rfl
    have heq1 : uDisc 1 = 3 / 2 := rfl
    rw [heq0, heq1]
    linarith [hpt (v 0) (hv 0), hpt (v 1) (hv 1)]
  have hlt : bdqmapQuantizedObj S 1 0 w y uOpt < bdqmapQuantizedObj S 1 0 w y uDisc := by
    rw [hobj_lam0 uOpt (fun i ↦ ne_of_mem_of_not_mem (huOpt_mem i) hX0),
      hobj_lam0 uDisc (fun i ↦ ne_of_mem_of_not_mem (huDisc_mem i) hXb0)]
    have heq0 : uOpt 0 = 7 / 4 := rfl
    have heq1 : uOpt 1 = 7 / 4 := rfl
    have hd0 : uDisc 0 = 3 / 2 := rfl
    have hd1 : uDisc 1 = 3 / 2 := rfl
    rw [heq0, heq1, hd0, hd1]
    have hstrict : Real.log ((7 / 4 : ℝ) ^ 2) + (7 / 4 : ℝ) ^ 2 / (7 / 4 : ℝ) ^ 2 <
        Real.log ((3 / 2 : ℝ) ^ 2) + (7 / 4 : ℝ) ^ 2 / (3 / 2 : ℝ) ^ 2 := by
      have hsub : Real.log ((7 / 4 : ℝ) ^ 2) - Real.log ((3 / 2 : ℝ) ^ 2) =
          Real.log (49 / 36 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      have hlog_lt : Real.log (49 / 36 : ℝ) < 13 / 36 := by
        have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 49 / 36) (by norm_num)
        linarith
      norm_num at hsub ⊢
      linarith
    linarith
  exact ⟨hSub, hOpt, hDisc, hlt⟩

end Papers.arxiv_2501_11860
