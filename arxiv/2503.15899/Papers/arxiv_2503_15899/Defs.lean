module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Chun Hu, Run-Yu Wang, "A
   note on the binomial distribution motivated by Chvátal's theorem and Tomasewski's theorem",
   arXiv:2503.15899, https://arxiv.org/abs/2503.15899v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic

/-!
# Definitions, Moments, and Reflection Symmetry for `stdDevProb`

Core definitions and elementary properties for *A note on the binomial distribution motivated by
Chvátal's theorem and Tomasewski's theorem* (`arXiv:2503.15899`), studying the probability
`f_n(k) = P(|B(n, k/n) - k| ≤ √Var(B(n, k/n)))` that a binomial random variable with mean `k` lies
within one standard deviation of its mean.

## Main declarations

* `Papers.arxiv_2503_15899.binomialParam`: probability parameter `k / n : unitInterval`.
* `Papers.arxiv_2503_15899.binomialRVMeasure`: canonical binomial law `Bin(n, k/n) : Measure ℕ`.
* `Papers.arxiv_2503_15899.binomialMean`, `Papers.arxiv_2503_15899.binomialVariance`: mean `k`
  and variance `k(n - k)/n` of `Bin(n, k/n)`.
* `Papers.arxiv_2503_15899.stdDevProb`: concentration probability `f_n(k)` within one standard
  deviation of the mean.
* `Papers.arxiv_2503_15899.natScaledProb`: exact integer numerator `n ^ n * f_n(k)`.
* `Papers.arxiv_2503_15899.stdDevProb_symm`: reflection symmetry `f_n(n - k) = f_n(k)`
  (Proposition 2.1).

## Source correspondence

Corresponds to `main.tex`:
* Section 1 (p. 2): definitions of `X_{n,k} ~ B(n, k/n)` and `f_n(k)`.
* Subsection 2.1: `integral_id_binomialRVMeasure`,
  `variance_id_binomialRVMeasure`, `stdDevProb_symm`, and `stdDevProb_sub_one`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_15899

/-- Probability parameter `k / n` in `[0, 1]` for `k ≤ n` (totalized to `0` when `n = 0`). -/
@[expose] noncomputable def binomialParam (n k : ℕ) (hk : k ≤ n) : unitInterval :=
  ⟨if n = 0 then 0 else (k : ℝ) / (n : ℝ), by
    split_ifs with hn
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n), ?_⟩
      exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (Nat.cast_le.mpr hk)⟩

@[simp]
theorem binomialParam_val {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((binomialParam n k hk : unitInterval) : ℝ) = (k : ℝ) / (n : ℝ) := by
  simp [binomialParam, Nat.ne_of_gt hn]

/-- Canonical binomial distribution `B(n, k/n)` on `ℕ` for `k ≤ n`. -/
@[expose] noncomputable def binomialRVMeasure (n k : ℕ) (hk : k ≤ n) : Measure ℕ :=
  ProbabilityTheory.binomial n (binomialParam n k hk)

theorem binomialRVMeasure_def (n k : ℕ) (hk : k ≤ n) :
    binomialRVMeasure n k hk = ProbabilityTheory.binomial n (binomialParam n k hk) := rfl

instance instIsProbabilityMeasureBinomialRVMeasure (n k : ℕ) (hk : k ≤ n) :
    IsProbabilityMeasure (binomialRVMeasure n k hk) := by
  rw [binomialRVMeasure_def]; infer_instance

/-- Mean `k` of `B(n, k/n)`. -/
@[expose] noncomputable def binomialMean (k : ℕ) : ℝ := (k : ℝ)

@[simp]
theorem binomialMean_def (k : ℕ) : binomialMean k = (k : ℝ) := rfl

/-- Variance `k(n - k) / n` of `B(n, k/n)`. -/
@[expose] noncomputable def binomialVariance (n k : ℕ) : ℝ :=
  (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ)

theorem binomialVariance_def (n k : ℕ) :
    binomialVariance n k = (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := rfl

theorem binomialVariance_nonneg {n k : ℕ} (hk : k ≤ n) : 0 ≤ binomialVariance n k := by
  rw [binomialVariance_def]
  have hnk : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  positivity

theorem binomialVariance_pos {n k : ℕ} (hk0 : 1 ≤ k) (hkn : k < n) :
    0 < binomialVariance n k := by
  rw [binomialVariance_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  positivity

@[simp]
theorem binomialVariance_zero (n : ℕ) : binomialVariance n 0 = 0 := by
  simp [binomialVariance_def]

@[simp]
theorem binomialVariance_self (n : ℕ) : binomialVariance n n = 0 := by
  simp [binomialVariance_def]

theorem binomialVariance_symm {n k : ℕ} (hk : k ≤ n) :
    binomialVariance n (n - k) = binomialVariance n k := by
  rw [binomialVariance_def, binomialVariance_def, Nat.cast_sub hk]
  ring

/-- Expectation identity `E[X_{n,k}] = k` for `X_{n,k} ~ B(n, k/n)` when `1 ≤ n`. -/
theorem integral_id_binomialRVMeasure {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ∫ x : ℕ, (x : ℝ) ∂binomialRVMeasure n k hk = binomialMean k := by
  rw [binomialRVMeasure_def, integral_binomial]
  have hsum :
      (∑ j ∈ Finset.Iic n,
        ((n.choose j : ℝ) * ((binomialParam n k hk : ℝ)) ^ j *
          (1 - (binomialParam n k hk : ℝ)) ^ (n - j)) • (j : ℝ)) =
      ∫ x : ℝ, x ∂Bin(ℝ, n, binomialParam n k hk) := by
    rw [integral_map_cast_binomial]
  rw [hsum]
  have hid :
      HasLaw (id : ℝ → ℝ) Bin(ℝ, n, binomialParam n k hk) Bin(ℝ, n, binomialParam n k hk) :=
    MeasurePreserving.hasLaw (MeasurePreserving.id _)
  have hint := integral_of_hasLaw_binomial hid
  simp only [id_eq, binomialParam_val hn hk, binomialMean_def] at hint ⊢
  rw [hint]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- Variance identity `Var(X_{n,k}) = k(n - k)/n` for `X_{n,k} ~ B(n, k/n)` when `1 ≤ n`. -/
theorem variance_id_binomialRVMeasure {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Var[fun x : ℕ ↦ (x : ℝ); binomialRVMeasure n k hk] = binomialVariance n k := by
  have hmap :
      (binomialRVMeasure n k hk).map (fun x : ℕ ↦ (x : ℝ)) =
        Bin(ℝ, n, binomialParam n k hk) := by
    rw [binomialRVMeasure_def, map_cast_binomial_eq_sum_dirac]
  have hlaw :
      HasLaw (fun x : ℕ ↦ (x : ℝ)) Bin(ℝ, n, binomialParam n k hk) (binomialRVMeasure n k hk) :=
    ⟨by fun_prop, hmap⟩
  rw [hlaw.variance_eq, TauCeti.Probability.variance_id_map_cast_binomial,
    binomialParam_val hn hk, binomialVariance_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- Probability `f_n(k) = P(|X_{n,k} - k| ≤ √Var(X_{n,k}))` that `X_{n,k} ~ B(n, k/n)` lies within
one standard deviation of its mean `k`. -/
@[expose] noncomputable def stdDevProb (n k : ℕ) (hk : k ≤ n) : ℝ :=
  (binomialRVMeasure n k hk).real
    {j : ℕ | |(j : ℝ) - (k : ℝ)| ≤ Real.sqrt (binomialVariance n k)}

theorem stdDevProb_def (n k : ℕ) (hk : k ≤ n) :
    stdDevProb n k hk =
      (binomialRVMeasure n k hk).real
        {j : ℕ | |(j : ℝ) - (k : ℝ)| ≤ Real.sqrt (binomialVariance n k)} := rfl

theorem stdDevProb_nonneg (n k : ℕ) (hk : k ≤ n) : 0 ≤ stdDevProb n k hk :=
  measureReal_nonneg

theorem stdDevProb_le_one (n k : ℕ) (hk : k ≤ n) : stdDevProb n k hk ≤ 1 := by
  rw [stdDevProb_def, ← probReal_univ (μ := binomialRVMeasure n k hk)]
  exact measureReal_mono (Set.subset_univ _)

private lemma abs_sub_le_sqrt_binomialVariance_iff {n k j : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    |(j : ℝ) - (k : ℝ)| ≤ Real.sqrt (binomialVariance n k) ↔
      n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) := by
  have hvar_nn : 0 ≤ binomialVariance n k := binomialVariance_nonneg hk
  rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hvar_nn,
    binomialVariance_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hn_pos]
  have hcast :
      (((n * (j - k) ^ 2 + n * (k - j) ^ 2 : ℕ) : ℝ) ≤ ((k * (n - k) : ℕ) : ℝ)) ↔
        ((j : ℝ) - (k : ℝ)) ^ 2 * (n : ℝ) ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
    rcases le_or_gt k j with hkj | hjk
    · have h1 : k - j = 0 := Nat.sub_eq_zero_of_le hkj
      simp only [h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hkj, Nat.cast_sub hk]
      constructor <;> intro h <;> nlinarith
    · have h1 : j - k = 0 := Nat.sub_eq_zero_of_le hjk.le
      simp only [h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hjk.le, Nat.cast_sub hk]
      constructor <;> intro h <;> nlinarith
  exact_mod_cast hcast.symm

/-- Exact finite-sum expression for `f_n(k)` over `j ∈ {0, ..., n}`. -/
theorem stdDevProb_eq_sum {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    stdDevProb n k hk =
      ∑ j ∈ Finset.Iic n,
        if n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) then
          (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j * (1 - (k : ℝ) / (n : ℝ)) ^ (n - j)
        else 0 := by
  rw [stdDevProb_def, binomialRVMeasure_def, binomial_eq_sum_dirac, Measure.real_def]
  have happly :
      (∑ j ∈ Finset.Iic n,
        ENNReal.ofReal ((n.choose j : ℝ) * ((binomialParam n k hk : ℝ)) ^ j *
          (1 - (binomialParam n k hk : ℝ)) ^ (n - j)) • Measure.dirac j)
          {j : ℕ | |(j : ℝ) - (k : ℝ)| ≤ Real.sqrt (binomialVariance n k)} =
      ∑ j ∈ Finset.Iic n,
        ENNReal.ofReal ((n.choose j : ℝ) * ((binomialParam n k hk : ℝ)) ^ j *
          (1 - (binomialParam n k hk : ℝ)) ^ (n - j)) *
          {j : ℕ | |(j : ℝ) - (k : ℝ)| ≤ Real.sqrt (binomialVariance n k)}.indicator 1 j := by
    induction Finset.Iic n using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
      simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  rw [happly, ENNReal.toReal_sum (fun j _ ↦ by
    by_cases hj : j ∈ {j : ℕ | |(j : ℝ) - (k : ℝ)| ≤ Real.sqrt (binomialVariance n k)} <;>
      simp [hj])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [abs_sub_le_sqrt_binomialVariance_iff hn hk, binomialParam_val hn hk]
  split_ifs with h
  · have hmem : j ∈ {j : ℕ | n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k)} :=
      Set.mem_ofPred_eq.mpr h
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ENNReal.toReal_ofReal]
    have hp0 : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by positivity
    have hp1 : (0 : ℝ) ≤ 1 - (k : ℝ) / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hk))
    positivity
  · have hnmem : j ∉ {j : ℕ | n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k)} :=
      fun hm ↦ h (Set.mem_ofPred_eq.mp hm)
    simp [Set.indicator_of_notMem hnmem]

/-- Exact integer numerator `n ^ n * f_n(k)` for rational verification. -/
def natScaledProb (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Iic n,
    if n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) then
      n.choose j * k ^ j * (n - k) ^ (n - j)
    else 0

theorem stdDevProb_eq_natScaledProb_div {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    stdDevProb n k hk = (natScaledProb n k : ℝ) / (n : ℝ) ^ n := by
  rw [stdDevProb_eq_sum hn hk, natScaledProb]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Finset.mem_Iic.mp hj
  split_ifs with h
  · simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hk]
    have h1 : (1 : ℝ) - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
      field_simp [hn_ne]
    rw [h1, div_pow, div_pow]
    have hmul :
        (n.choose j : ℝ) * ((k : ℝ) ^ j / (n : ℝ) ^ j) *
            (((n : ℝ) - (k : ℝ)) ^ (n - j) / (n : ℝ) ^ (n - j)) =
          (n.choose j : ℝ) * (k : ℝ) ^ j * ((n : ℝ) - (k : ℝ)) ^ (n - j) /
            ((n : ℝ) ^ j * (n : ℝ) ^ (n - j)) := by ring
    rw [hmul, ← pow_add, Nat.add_sub_of_le hjn]
  · simp

/-- At `k = 0`, `f_n(0) = 1`. -/
theorem stdDevProb_zero {n : ℕ} (hn : 1 ≤ n) : stdDevProb n 0 (Nat.zero_le n) = 1 := by
  rw [stdDevProb_eq_sum hn (Nat.zero_le n), Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [ite_eq_right_iff]
    intro h
    simp only [Nat.sub_zero, zero_tsub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_mul, nonpos_iff_eq_zero, mul_eq_zero, pow_eq_zero_iff] at h
    rcases h with rfl | rfl
    · omega
    · exact False.elim (hj0 rfl)
  · simp

/-- At `k = n`, `f_n(n) = 1`. -/
theorem stdDevProb_self {n : ℕ} (hn : 1 ≤ n) : stdDevProb n n le_rfl = 1 := by
  rw [stdDevProb_eq_sum hn le_rfl, Finset.sum_eq_single n]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hn_ne]
  · intro j _ hjn
    rw [ite_eq_right_iff]
    intro h
    simp only [Nat.sub_self, mul_zero, nonpos_iff_eq_zero, add_eq_zero, mul_eq_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at h
    rcases h with ⟨rfl | h1, _⟩
    · omega
    · omega
  · simp

/-- Exact closed form `f_n(1) = ((n - 1) / n) ^ (n - 1)` for all `n ≥ 1`. -/
theorem stdDevProb_one {n : ℕ} (hn : 1 ≤ n) :
    stdDevProb n 1 hn = (((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) := by
  rw [stdDevProb_eq_sum hn hn, Finset.sum_eq_single 1]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcond : n * (1 - 1) ^ 2 + n * (1 - 1) ^ 2 ≤ 1 * (n - 1) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), Nat.choose_one_right,
      Nat.cast_one, pow_one]
    have h1 : (1 : ℝ) - (1 : ℝ) / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_ne]
    rw [h1]
    field_simp [hn_ne]
  · intro j _ hj1
    rw [ite_eq_right_iff]
    intro h
    rcases eq_or_ne j 0 with rfl | hj0
    · simp at h; omega
    · have h1 : 1 ≤ j - 1 := by omega
      have h2 : 1 ≤ (j - 1) ^ 2 := Nat.one_le_pow 2 (j - 1) h1
      have h3 : n * 1 ≤ n * (j - 1) ^ 2 := Nat.mul_le_mul_left n h2
      omega
  · intro hnot
    exact False.elim (hnot (Finset.mem_Iic.mpr hn))

theorem stdDevProb_one_eq_one_of_eq_one : stdDevProb 1 1 le_rfl = 1 := by
  rw [stdDevProb_one le_rfl]; norm_num

/-- **Proposition 2.1**: for every `n ≥ 1` and `k ∈ {0, ..., n}`,
`f_n(n - k) = f_n(k)`. -/
theorem stdDevProb_symm {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) :
    stdDevProb n (n - k) (Nat.sub_le n k) = stdDevProb n k hk := by
  rw [stdDevProb_eq_sum hn (Nat.sub_le n k), stdDevProb_eq_sum hn hk]
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Iic.mpr (Nat.sub_le n j)
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := Finset.mem_Iic.mp hj₁
    have h2 := Finset.mem_Iic.mp hj₂
    omega
  · intro m hm
    have hmn := Finset.mem_Iic.mp hm
    exact ⟨n - m, Finset.mem_Iic.mpr (Nat.sub_le n m), by omega⟩
  · intro j hj
    have hjn := Finset.mem_Iic.mp hj
    have hsub_k : n - (n - k) = k := Nat.sub_sub_self hk
    have hsub_j : n - (n - j) = j := Nat.sub_sub_self hjn
    have hcond :
        (n * ((n - j) - k) ^ 2 + n * (k - (n - j)) ^ 2 ≤ k * (n - k)) ↔
          (n * (j - (n - k)) ^ 2 + n * ((n - k) - j) ^ 2 ≤ (n - k) * (n - (n - k))) := by
      have h1 : (n - j) - k = (n - k) - j := by omega
      have h2 : k - (n - j) = j - (n - k) := by omega
      rw [h1, h2, hsub_k, add_comm (n * ((n - k) - j) ^ 2), mul_comm k (n - k)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp1 : (1 : ℝ) - ((n - k : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hk]; field_simp [hn_ne]; ring
    have hp2 : (1 : ℝ) - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hk]; field_simp [hn_ne]
    simp only [hcond]
    split_ifs with h
    · rw [Nat.choose_symm hjn, hsub_j, hp1, hp2]
      ring
    · rfl

/-- Special case `k = 1` of Proposition 2.1: `f_n(n - 1) = f_n(1)`. -/
theorem stdDevProb_sub_one {n : ℕ} (hn : 1 ≤ n) :
    stdDevProb n (n - 1) (Nat.sub_le n 1) = stdDevProb n 1 hn :=
  stdDevProb_symm hn hn

end Papers.arxiv_2503_15899
