module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus-Pablo Toledo-Zucco, Frédéric
   Gouaisbaut, Gaetan Chapput, "Reduced-order Smith predictor for state feedback control with
   guaranteed stability", arXiv:2512.02579 (v1), https://arxiv.org/abs/2512.02579. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_02579.ClosedLoopStability
public import Papers.arxiv_2512_02579.GalerkinPwLinear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Certified Matrix Exponential Quadrature and Rational Gram LMI Infrastructure

This module provides certified Taylor-series error bounds for matrix exponentials and
piecewise-linear hat-basis quadratures, fast integer Gram positivity checks, and entrywise
perturbation bounds for the closed-loop LMI matrix `matrixLambda` in Toledo-Zucco, Gouaisbaut,
and Chapput (arXiv:2512.02579v1).
-/

public section

namespace Papers.arxiv_2512_02579

open Filter Finset Matrix MeasureTheory Topology intervalIntegral

/-! ### 1. Matrix Exponential Entrywise Series and Taylor Remainder Bounds -/

theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simp
    simp_rw [Finset.sum_insert his]
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

theorem hasSum_matrix_of_entrywise {n m : Type*}
    (f : ℕ → Matrix n m ℝ) (S : Matrix n m ℝ)
    (h : ∀ i j, HasSum (fun k ↦ f k i j) (S i j)) : HasSum f S := by
  have hpi : Tendsto (fun s : Finset ℕ ↦ fun i j ↦ ∑ k ∈ s, f k i j)
      atTop (𝓝 (fun i j ↦ S i j)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
  change Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, f k) atTop (𝓝 S)
  refine hpi.congr fun s ↦ ?_
  ext i j
  simp

theorem pow_entry_abs_le_of_rowAbsSum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (R : ℝ) (hM : ∀ i : Fin n, ∑ j : Fin n, |M i j| ≤ R) (hR : 0 ≤ R) :
    ∀ k : ℕ, ∀ i j : Fin n, |(M ^ k) i j| ≤ R ^ k := by
  intro k
  induction k with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    intro i j
    rw [pow_succ']
    change |(M * M ^ k) i j| ≤ R ^ (k + 1)
    rw [Matrix.mul_apply]
    calc |∑ c : Fin n, M i c * (M ^ k) c j|
      _ ≤ ∑ c : Fin n, |M i c * (M ^ k) c j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin n, |M i c| * R ^ k := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (ih c j) (abs_nonneg _)
      _ = (∑ c : Fin n, |M i c|) * R ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ R * R ^ k := mul_le_mul_of_nonneg_right (hM i) (by positivity)
      _ = R ^ (k + 1) := (pow_succ' R k).symm

theorem exp_entry_eq_tsum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (R : ℝ) (hM : ∀ i : Fin n, ∑ j : Fin n, |M i j| ≤ R) (hR : 0 ≤ R) (a b : Fin n) :
    NormedSpace.exp M a b = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (M ^ k) a b := by
  have hpow := pow_entry_abs_le_of_rowAbsSum M R hM hR
  have hSumm : ∀ i j : Fin n, Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (M ^ k) i j) := by
    intro i j
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial R) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hpow k i j) (Nat.cast_nonneg _)
  let S : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (M ^ k) i j
  have hSum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • M ^ k) S := by
    apply hasSum_matrix_of_entrywise
    intro i j
    simpa [S] using (hSumm i j).hasSum
  have hexp : NormedSpace.exp M = S := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact hSum.tsum_eq
  rw [hexp]
  rfl

theorem continuous_exp_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A) a b) := by
  let R : ℝ := ∑ i : Fin n, ∑ j : Fin n, |A i j|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R := fun i ↦
    Finset.single_le_sum (f := fun x ↦ ∑ j : Fin n, |A x j|)
      (fun x _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hpowA := pow_entry_abs_le_of_rowAbsSum A R hA hR
  rw [continuous_iff_continuousAt]
  intro t0
  let M : ℝ := |t0| + 1
  have hM : 0 < M := by positivity
  have hContOn : ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (t ^ k * (A ^ k) a b))
      (Set.Icc (-M) M) := by
    refine continuousOn_tsum (u := fun k : ℕ ↦ (M * R) ^ k / (k.factorial : ℝ)) ?_
      (Real.summable_pow_div_factorial (M * R)) ?_
    · intro k
      exact (continuous_const.mul ((continuous_pow k).mul continuous_const)).continuousOn
    · intro k t ht
      rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, abs_mul, abs_pow]
      have htM : |t| ≤ M := abs_le.mpr ht
      have hle : |t| ^ k * |(A ^ k) a b| ≤ (M * R) ^ k := by
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) htM k) (hpowA k a b)
          (abs_nonneg _) (pow_nonneg hM.le k)
      calc (k.factorial : ℝ)⁻¹ * (|t| ^ k * |(A ^ k) a b|)
        _ ≤ (k.factorial : ℝ)⁻¹ * (M * R) ^ k := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (M * R) ^ k / (k.factorial : ℝ) := by rw [div_eq_mul_inv, mul_comm]
  have hEq : ∀ t : ℝ, NormedSpace.exp (t • A) a b =
      ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (t ^ k * (A ^ k) a b) := by
    intro t
    have htA : ∀ i : Fin n, ∑ j : Fin n, |(t • A) i j| ≤ |t| * R := by
      intro i
      calc ∑ j : Fin n, |(t • A) i j|
        _ = |t| * ∑ j : Fin n, |A i j| := by simp [abs_mul, ← Finset.mul_sum]
        _ ≤ |t| * R := mul_le_mul_of_nonneg_left (hA i) (abs_nonneg _)
    rw [exp_entry_eq_tsum (t • A) (|t| * R) htA (mul_nonneg (abs_nonneg _) hR) a b]
    refine tsum_congr fun k ↦ ?_
    simp [smul_pow]
  simp_rw [hEq]
  exact hContOn.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t0])
    (by linarith [le_abs_self t0]))

private lemma factorial_add_ge (K0 m : ℕ) :
    K0.factorial * (K0 + 1) ^ m ≤ (K0 + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    have hmul : K0 + 1 ≤ K0 + m + 1 := by omega
    calc K0.factorial * ((K0 + 1) ^ m * (K0 + 1))
      _ = (K0 + 1) * (K0.factorial * (K0 + 1) ^ m) := by ring
      _ ≤ (K0 + m + 1) * (K0 + m).factorial := Nat.mul_le_mul hmul ih

theorem exp_smul_entry_sub_sum_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (R : ℝ) (hR : 0 ≤ R) (hA : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R)
    {t M : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) (K0 : ℕ) (hMR : M * R < (K0 + 1 : ℝ))
    (a b : Fin n) :
    |NormedSpace.exp (t • A) a b -
        ∑ k ∈ Finset.range K0, (t ^ k / (k.factorial : ℝ)) * (A ^ k) a b| ≤
      (M * R) ^ K0 / (K0.factorial : ℝ) * ((K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - M * R)) := by
  have hM0 : 0 ≤ M := ht0.trans htM
  have htA : ∀ i : Fin n, ∑ j : Fin n, |(t • A) i j| ≤ t * R := by
    intro i
    calc ∑ j : Fin n, |(t • A) i j|
      _ = ∑ j : Fin n, |t| * |A i j| := by simp [abs_mul]
      _ = t * ∑ j : Fin n, |A i j| := by
          rw [← Finset.mul_sum, abs_of_nonneg ht0]
      _ ≤ t * R := mul_le_mul_of_nonneg_left (hA i) ht0
  have htsum := exp_entry_eq_tsum (t • A) (t * R) htA (mul_nonneg ht0 hR) a b
  have hpowA := pow_entry_abs_le_of_rowAbsSum A R hA hR
  let f : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ * ((t • A) ^ k) a b
  have hSumm : Summable f := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (t * R)) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    simp only [f, smul_pow, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
    have hle : |t ^ k| * |(A ^ k) a b| ≤ (t * R) ^ k := by
      rw [mul_pow, abs_of_nonneg (pow_nonneg ht0 k)]
      exact mul_le_mul_of_nonneg_left (hpowA k a b) (pow_nonneg ht0 k)
    calc (k.factorial : ℝ)⁻¹ * (|t ^ k| * |(A ^ k) a b|)
      _ ≤ (k.factorial : ℝ)⁻¹ * (t * R) ^ k :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (t * R) ^ k / (k.factorial : ℝ) := by rw [div_eq_mul_inv, mul_comm]
  have hsplit := hSumm.sum_add_tsum_nat_add K0
  have hsub : NormedSpace.exp (t • A) a b -
      ∑ k ∈ Finset.range K0, (t ^ k / (k.factorial : ℝ)) * (A ^ k) a b =
      ∑' m : ℕ, f (m + K0) := by
    rw [htsum]
    have hsum_eq : ∑ k ∈ Finset.range K0, f k =
        ∑ k ∈ Finset.range K0, (t ^ k / (k.factorial : ℝ)) * (A ^ k) a b := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [f, smul_pow, div_eq_mul_inv]
      ring
    linarith [hsplit, hsum_eq]
  rw [hsub]
  let q : ℝ := M * R / (K0 + 1 : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one (by positivity)).2 hMR
  let C : ℝ := (M * R) ^ K0 / (K0.factorial : ℝ)
  have hC0 : 0 ≤ C := by positivity
  have hSummGeom : Summable (fun m : ℕ ↦ C * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hTerm : ∀ m : ℕ, ‖f (m + K0)‖ ≤ C * q ^ m := by
    intro m
    rw [Real.norm_eq_abs]
    simp only [f, smul_pow, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
    have h1 : |t ^ (m + K0)| * |(A ^ (m + K0)) a b| ≤ (M * R) ^ (m + K0) := by
      rw [abs_of_nonneg (pow_nonneg ht0 _), mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ ht0 htM _) (hpowA _ a b)
        (abs_nonneg _) (pow_nonneg hM0 _)
    have h2 : ((K0.factorial : ℝ) * ((K0 + 1 : ℝ) ^ m)) ≤ ((m + K0).factorial : ℝ) := by
      have hn := factorial_add_ge K0 m
      rw [Nat.add_comm K0 m] at hn
      exact_mod_cast hn
    have hfactpos : (0 : ℝ) < (K0.factorial : ℝ) * (K0 + 1 : ℝ) ^ m := by positivity
    calc ((m + K0).factorial : ℝ)⁻¹ * (|t ^ (m + K0)| * |(A ^ (m + K0)) a b|)
      _ ≤ ((m + K0).factorial : ℝ)⁻¹ * (M * R) ^ (m + K0) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((K0.factorial : ℝ) * (K0 + 1 : ℝ) ^ m)⁻¹ * (M * R) ^ (m + K0) := by
          gcongr
      _ = C * q ^ m := by
          simp only [C, q, pow_add, div_pow]
          field_simp
  have hSummF : Summable (fun m : ℕ ↦ f (m + K0)) :=
    Summable.of_norm_bounded hSummGeom hTerm
  have hNorm : |∑' m : ℕ, f (m + K0)| ≤ ∑' m : ℕ, C * q ^ m := by
    calc |∑' m : ℕ, f (m + K0)|
      _ = ‖∑' m : ℕ, f (m + K0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖f (m + K0)‖ := norm_tsum_le_tsum_norm hSummF.norm
      _ ≤ ∑' m : ℕ, C * q ^ m := hSummF.norm.tsum_le_tsum hTerm hSummGeom
  have hGeomVal : ∑' m : ℕ, C * q ^ m =
      (M * R) ^ K0 / (K0.factorial : ℝ) * ((K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - M * R)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have hden : (K0 + 1 : ℝ) - M * R ≠ 0 := by linarith
    simp only [C, q]
    field_simp
  exact hNorm.trans_eq hGeomVal

/-! ### 2. Piecewise-Linear Hat Basis Bounds and Exact Polynomial Moments -/

private theorem meshStep_eq (D : ℝ) (N : ℕ) : meshStep D N = D / ((N : ℝ) - 1) := rfl
private theorem pwLinearBasis_eq (D : ℝ) (N : ℕ) (j : Fin N) (ζ : ℝ) :
    let h := meshStep D N; let x := (j.val : ℝ); let y := (N : ℝ); pwLinearBasis D N j ζ =
    if j.val = 0 then if ζ ∈ Set.Icc 0 h then -(1 / h) * (ζ - h) else 0 else if j.val + 1 = N then
      if ζ ∈ Set.Icc ((y - 2) * h) ((y - 1) * h) then (1 / h) * (ζ - (y - 2) * h) else 0
    else if ζ ∈ Set.Icc ((x - 1) * h) (x * h) then (1 / h) * (ζ - (x - 1) * h)
    else if ζ ∈ Set.Ioc (x * h) ((x + 1) * h) then -(1 / h) * (ζ - (x + 1) * h) else 0 := rfl

theorem pwLinearBasis_nonneg_le_one {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N)
    (j : Fin N) (ζ : ℝ) :
    0 ≤ pwLinearBasis D N j ζ ∧ pwLinearBasis D N j ζ ≤ 1 := by
  have hh : 0 < meshStep D N := meshStep_pos hD hN
  rw [pwLinearBasis_eq]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ite_true]
    split_ifs with h0
    · constructor
      · nlinarith [h0.1, h0.2, one_div_pos.mpr hh]
      · nlinarith [h0.1, h0.2, mul_one_div_cancel hh.ne']
    · exact ⟨le_rfl, zero_le_one⟩
  · simp only [hj0, ite_false]
    by_cases hjN : j.val + 1 = N
    · simp only [hjN, ite_true]
      split_ifs with hN1
      · constructor
        · nlinarith [hN1.1, hN1.2, one_div_pos.mpr hh]
        · nlinarith [hN1.1, hN1.2, mul_one_div_cancel hh.ne']
      · exact ⟨le_rfl, zero_le_one⟩
    · simp only [hjN, ite_false]
      split_ifs with h1 h2
      · constructor
        · nlinarith [h1.1, h1.2, one_div_pos.mpr hh]
        · nlinarith [h1.1, h1.2, mul_one_div_cancel hh.ne']
      · constructor
        · nlinarith [h2.1, h2.2, one_div_pos.mpr hh]
        · nlinarith [h2.1, h2.2, mul_one_div_cancel hh.ne']
      · exact ⟨le_rfl, zero_le_one⟩

/-- Left-slope rational moment on $[0, 1]$. -/ @[expose] def hatLeftMoment (m k : ℕ) : ℚ :=
  ((m + 1 : ℚ) ^ (k + 2) - (m : ℚ) ^ (k + 2)) / (((k + 1 : ℚ) * (k + 2))) -
    (m : ℚ) ^ (k + 1) / (k + 1 : ℚ)

/-- Right-slope rational moment on $[0, 1]$. -/ @[expose] def hatRightMoment (m k : ℕ) : ℚ :=
  (m + 1 : ℚ) ^ (k + 1) / (k + 1 : ℚ) -
    ((m + 1 : ℚ) ^ (k + 2) - (m : ℚ) ^ (k + 2)) / (((k + 1 : ℚ) * (k + 2)))

/-- Taylor moment of hat function $j$. -/
@[expose] def hatBasisMoment (D : ℚ) (N : ℕ) (j : Fin N) (k : ℕ) : ℚ :=
  let h := D / ((N : ℚ) - 1)
  (h ^ (k + 1) / (k.factorial : ℚ)) *
    ((if 0 < j.val then hatLeftMoment (N - 1 - j.val) k else 0) +
      (if j.val + 1 < N then hatRightMoment (N - 2 - j.val) k else 0))

private lemma hasDerivAt_sub_pow (D : ℝ) (n : ℕ) (ζ : ℝ) :
    HasDerivAt (fun x ↦ (D - x) ^ (n + 1)) ((n + 1 : ℝ) * (D - ζ) ^ n * (-1)) ζ := by
  have hd : HasDerivAt (fun x ↦ D - x) (-1) ζ := (hasDerivAt_id ζ).const_sub D
  convert hd.pow (n + 1) using 1
  simp

private lemma integral_sub_pow_mul_leftRamp (D a b : ℝ) (k : ℕ) (hab : a < b) :
    ∫ ζ in a..b, (D - ζ) ^ k * ((ζ - a) / (b - a)) =
      ((D - a) ^ (k + 2) - (D - b) ^ (k + 2)) / ((b - a) * (k + 1 : ℝ) * (k + 2 : ℝ)) -
        (D - b) ^ (k + 1) / (k + 1 : ℝ) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let F : ℝ → ℝ := fun ζ ↦
    -((ζ - a) / (b - a)) * (D - ζ) ^ (k + 1) / (k + 1 : ℝ) -
      (D - ζ) ^ (k + 2) / ((b - a) * (k + 1 : ℝ) * (k + 2 : ℝ))
  have hF : ∀ ζ ∈ Set.uIcc a b,
      HasDerivAt F ((D - ζ) ^ k * ((ζ - a) / (b - a))) ζ := by
    intro ζ _
    have hd2 : HasDerivAt (fun x ↦ (x - a) / (b - a)) (1 / (b - a)) ζ := by
      simpa using ((hasDerivAt_id ζ).sub_const a).div_const (b - a)
    have hpow1 := hasDerivAt_sub_pow D k ζ
    have hpow2 : HasDerivAt (fun x ↦ (D - x) ^ (k + 2))
        ((k + 2 : ℝ) * (D - ζ) ^ (k + 1) * (-1)) ζ := by
      convert hasDerivAt_sub_pow D (k + 1) ζ using 2
      push_cast; ring
    have hterm1 : HasDerivAt
        (fun x ↦ -((x - a) / (b - a)) * (D - x) ^ (k + 1) / (k + 1 : ℝ))
        ((-(1 / (b - a)) * (D - ζ) ^ (k + 1) +
          (-((ζ - a) / (b - a))) * ((k + 1 : ℝ) * (D - ζ) ^ k * (-1))) / (k + 1 : ℝ)) ζ :=
      ((hd2.neg).mul hpow1).div_const (k + 1 : ℝ)
    have hterm2 : HasDerivAt
        (fun x ↦ (D - x) ^ (k + 2) / ((b - a) * (k + 1 : ℝ) * (k + 2 : ℝ)))
        (((k + 2 : ℝ) * (D - ζ) ^ (k + 1) * (-1)) / ((b - a) * (k + 1 : ℝ) * (k + 2 : ℝ))) ζ :=
      hpow2.div_const _
    refine (hterm1.sub hterm2).congr_deriv ?_
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hint : IntervalIntegrable (fun ζ ↦ (D - ζ) ^ k * ((ζ - a) / (b - a)))
      MeasureTheory.volume a b :=
    ((continuous_const.sub continuous_id).pow k |>.mul
      ((continuous_id.sub continuous_const).div_const (b - a))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, sub_self, zero_div, neg_zero, zero_mul, zero_sub]
  rw [div_self hba]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma integral_sub_pow_mul_rightRamp (D a b : ℝ) (k : ℕ) (hab : a < b) :
    ∫ ζ in a..b, (D - ζ) ^ k * ((b - ζ) / (b - a)) =
      (D - a) ^ (k + 1) / (k + 1 : ℝ) -
        ((D - a) ^ (k + 2) - (D - b) ^ (k + 2)) / ((b - a) * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlin : (fun ζ ↦ (D - ζ) ^ k * ((b - ζ) / (b - a))) =
      fun ζ ↦ (D - ζ) ^ k - (D - ζ) ^ k * ((ζ - a) / (b - a)) := by
    ext ζ
    field_simp
    ring
  rw [hlin]
  have hint1 : IntervalIntegrable (fun ζ ↦ (D - ζ) ^ k) MeasureTheory.volume a b :=
    ((continuous_const.sub continuous_id).pow k).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun ζ ↦ (D - ζ) ^ k * ((ζ - a) / (b - a)))
      MeasureTheory.volume a b :=
    ((continuous_const.sub continuous_id).pow k |>.mul
      ((continuous_id.sub continuous_const).div_const (b - a))).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2, integral_sub_pow_mul_leftRamp D a b k hab]
  have hpow : ∫ ζ in a..b, (D - ζ) ^ k = ((D - a) ^ (k + 1) - (D - b) ^ (k + 1)) / (k + 1 : ℝ) := by
    have hG : ∀ ζ ∈ Set.uIcc a b,
        HasDerivAt (fun ζ ↦ -(D - ζ) ^ (k + 1) / (k + 1 : ℝ)) ((D - ζ) ^ k) ζ := fun ζ _ ↦ by
      refine (((hasDerivAt_sub_pow D k ζ).neg).div_const (k + 1 : ℝ)).congr_deriv ?_
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint1]; ring
  rw [hpow]; ring

private lemma pwLinearBasis_eqOn_Ioo {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N)
    (j : Fin N) (i : ℕ) (hi : i + 1 < N) :
    Set.EqOn (fun ζ ↦ pwLinearBasis D N j ζ)
      (fun ζ ↦
        let h := meshStep D N
        if i + 1 = j.val then (ζ - (i : ℝ) * h) / h
        else if i = j.val then (((i + 1 : ℕ) : ℝ) * h - ζ) / h
        else 0)
      (Set.Ioo ((i : ℝ) * meshStep D N) (((i + 1 : ℕ) : ℝ) * meshStep D N)) := by
  intro ζ hζ
  have hh : 0 < meshStep D N := meshStep_pos hD hN
  have hζ_lt : ζ < ((i + 1 : ℕ) : ℝ) * meshStep D N := hζ.2
  have hζ_gt : (i : ℝ) * meshStep D N < ζ := hζ.1
  push_cast at hζ_lt hζ_gt ⊢
  rw [pwLinearBasis_eq]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ite_true]
    by_cases hij : i = 0
    · have hζ0 : 0 < ζ := by simpa [hij] using hζ_gt
      have hζ1 : ζ < meshStep D N := by simpa [hij] using hζ_lt
      have hmem : ζ ∈ Set.Icc 0 (meshStep D N) := ⟨hζ0.le, hζ1.le⟩
      simp [hij, hmem]
      ring
    · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have hji : ¬ i + 1 = 0 := by omega
      have hnot : ¬ ζ ∈ Set.Icc 0 (meshStep D N) := fun hm ↦ by nlinarith [hm.2]
      simp only [hji, hij, ite_false, hnot]
  · simp only [hj0, ite_false]
    by_cases hjN : j.val + 1 = N
    · simp only [hjN, ite_true]
      have hij : i ≠ j.val := by omega
      by_cases hji : i + 1 = j.val
      · have hNi : (i : ℝ) = (N : ℝ) - 2 := by
          have h1 : i + 2 = N := by omega
          have h2 : (i : ℝ) + 2 = N := by exact_mod_cast h1
          linarith
        have hmem : ζ ∈ Set.Icc (((N : ℝ) - 2) * meshStep D N)
            (((N : ℝ) - 1) * meshStep D N) := by
          constructor
          · rw [← hNi]; exact hζ_gt.le
          · have hN1' : (i : ℝ) + 1 = (N : ℝ) - 1 := by linarith
            rw [← hN1']; exact hζ_lt.le
        simp only [hji, ite_true, hmem, hNi]
        ring
      · have hile : i + 2 ≤ N - 1 := by omega
        have hi_le : (i : ℝ) + 1 ≤ (N : ℝ) - 2 := by
          have h1 : (i : ℝ) + 2 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hile
          have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (by omega : 1 ≤ N)
          linarith
        have hnot : ¬ ζ ∈ Set.Icc (((N : ℝ) - 2) * meshStep D N)
            (((N : ℝ) - 1) * meshStep D N) := fun hm ↦ by nlinarith [hm.1]
        simp only [hji, hij, ite_false, hnot]
    · simp only [hjN, ite_false]
      by_cases hji : i + 1 = j.val
      · have hij_r : (i : ℝ) = (j.val : ℝ) - 1 := by
          have h1 : (i : ℝ) + 1 = j.val := by exact_mod_cast hji
          linarith
        have hmem : ζ ∈ Set.Icc (((j.val : ℝ) - 1) * meshStep D N)
            ((j.val : ℝ) * meshStep D N) := by
          constructor
          · rw [← hij_r]; exact hζ_gt.le
          · have h1 : (i : ℝ) + 1 = j.val := by exact_mod_cast hji
            rw [← h1]; exact hζ_lt.le
        simp only [hji, ite_true, hmem, hij_r]
        ring
      · by_cases hij : i = j.val
        · have hij_r : (i : ℝ) = (j.val : ℝ) := by exact_mod_cast hij
          have hji' : ¬ j.val + 1 = j.val := by omega
          have hnot1 : ¬ ζ ∈ Set.Icc (((j.val : ℝ) - 1) * meshStep D N)
              ((j.val : ℝ) * meshStep D N) := fun hm ↦ by nlinarith [hm.2]
          have hmem2 : ζ ∈ Set.Ioc ((j.val : ℝ) * meshStep D N)
              (((j.val : ℝ) + 1) * meshStep D N) := by
            rw [← hij_r]
            exact ⟨hζ_gt, hζ_lt.le⟩
          simp [hij, hnot1, hmem2]
          ring
        · have hjpos : 1 ≤ j.val := by omega
          have hnot1 : ¬ ζ ∈ Set.Icc (((j.val : ℝ) - 1) * meshStep D N)
              ((j.val : ℝ) * meshStep D N) := by
            intro hm
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have hle : i + 1 ≤ j.val - 1 := by omega
              have h1 : (i : ℝ) + 1 ≤ ((j.val - 1 : ℕ) : ℝ) := by exact_mod_cast hle
              have h2 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
                rw [Nat.cast_sub hjpos]; simp
              nlinarith [hm.1]
            · have hle : (j.val : ℝ) ≤ i := by exact_mod_cast (show j.val ≤ i by omega)
              nlinarith [hm.2]
          have hnot2 : ¬ ζ ∈ Set.Ioc ((j.val : ℝ) * meshStep D N)
              (((j.val : ℝ) + 1) * meshStep D N) := by
            intro hm
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have hle : (i : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i + 1 ≤ j.val by omega)
              nlinarith [hm.1]
            · have hle : (j.val : ℝ) + 1 ≤ i := by exact_mod_cast (show j.val + 1 ≤ i by omega)
              nlinarith [hm.2]
          simp only [hji, hij, ite_false, hnot1, hnot2]

theorem integral_sub_pow_div_factorial_mul_pwLinearBasis {Dq : ℚ} {N : ℕ}
    (hD : 0 < Dq) (hN : 2 ≤ N) (j : Fin N) (k : ℕ) :
    ∫ ζ in (0 : ℝ)..(Dq : ℝ),
        (((Dq : ℝ) - ζ) ^ k / (k.factorial : ℝ)) * pwLinearBasis (Dq : ℝ) N j ζ =
      (hatBasisMoment Dq N j k : ℝ) := by
  let D : ℝ := (Dq : ℝ)
  have hDpos : 0 < D := Rat.cast_pos.mpr hD
  have hh : 0 < meshStep D N := meshStep_pos hDpos hN
  have hint_all : IntervalIntegrable
      (fun ζ ↦ ((D - ζ) ^ k / (k.factorial : ℝ)) * pwLinearBasis D N j ζ)
      MeasureTheory.volume 0 D := by
    have hc1 : ContinuousOn (fun ζ ↦ (D - ζ) ^ k / (k.factorial : ℝ)) (Set.Icc 0 D) :=
      (((continuous_const.sub continuous_id).pow k).div_const _).continuousOn
    have hc2 : ContinuousOn (fun ζ ↦ pwLinearBasis D N j ζ) (Set.Icc 0 D) := by
      simpa [Set.uIcc_of_le hDpos.le] using pwLinearBasis_continuousOn hDpos hN j
    have hmul : ContinuousOn
        (fun ζ ↦ ((D - ζ) ^ k / (k.factorial : ℝ)) * pwLinearBasis D N j ζ) (Set.Icc 0 D) :=
      hc1.mul hc2
    exact hmul.intervalIntegrable_of_Icc hDpos.le
  let f : ℕ → ℝ := fun i ↦ (i : ℝ) * meshStep D N
  have hf0 : f 0 = 0 := by simp [f]
  have hfN : f (N - 1) = D := by
    simp only [f, meshStep_eq]
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ N)
    rw [hNcast]
    field_simp
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (n := N - 1) (a := f)
    (f := fun ζ ↦ ((D - ζ) ^ k / (k.factorial : ℝ)) * pwLinearBasis D N j ζ)
    fun i hi ↦ hint_all.mono_set (by
      have hfi : f i ≤ f (i + 1) := by
        dsimp [f]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hh.le
      rw [Set.uIcc_of_le hfi, Set.uIcc_of_le hDpos.le]
      refine Set.Icc_subset_Icc (by dsimp [f]; positivity) ?_
      rw [← hfN]
      dsimp [f]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i + 1 ≤ N - 1 by omega)) hh.le)
  rw [hf0, hfN] at hsplit
  rw [← hsplit]
  have hcell : ∀ i ∈ Finset.range (N - 1),
      (∫ ζ in f i..f (i + 1), ((D - ζ) ^ k / (k.factorial : ℝ)) * pwLinearBasis D N j ζ) =
        (meshStep D N ^ (k + 1) / (k.factorial : ℝ)) *
          ((if i + 1 = j.val then (hatLeftMoment (N - 1 - j.val) k : ℝ) else 0) +
            (if i = j.val then (hatRightMoment (N - 2 - j.val) k : ℝ) else 0)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : i + 1 < N := by omega
    have hlt : f i < f (i + 1) := by
      dsimp [f]
      have : (i : ℝ) < ((i + 1 : ℕ) : ℝ) := by norm_cast; omega
      exact mul_lt_mul_of_pos_right this hh
    have hdiff : f (i + 1) - f i = meshStep D N := by
      dsimp [f]; push_cast; ring
    have hae : ∀ᵐ ζ ∂MeasureTheory.volume, ζ ∈ Set.uIoc (f i) (f (i + 1)) →
        ((D - ζ) ^ k / (k.factorial : ℝ)) * pwLinearBasis D N j ζ =
          (k.factorial : ℝ)⁻¹ * ((D - ζ) ^ k *
            (if i + 1 = j.val then (ζ - f i) / (f (i + 1) - f i)
            else if i = j.val then (f (i + 1) - ζ) / (f (i + 1) - f i)
            else 0)) := by
      have hne : ∀ᵐ ζ ∂MeasureTheory.volume, ζ ≠ f (i + 1) :=
        MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [hne] with ζ hζne hζmem
      rw [Set.uIoc_of_le hlt.le] at hζmem
      have hmem_oo : ζ ∈ Set.Ioo (f i) (f (i + 1)) := ⟨hζmem.1, lt_of_le_of_ne hζmem.2 hζne⟩
      have hpw := pwLinearBasis_eqOn_Ioo hDpos hN j i hi' hmem_oo
      dsimp only at hpw
      rw [hpw, hdiff]
      simp only [f]
      ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
    have hDfi : D - f i = ((N - 1 - i : ℕ) : ℝ) * meshStep D N := by
      rw [congr_arg (· - f i) hfN.symm]
      dsimp [f]
      rw [Nat.cast_sub (by omega : i ≤ N - 1)]
      ring
    have hDf1 : D - f (i + 1) = ((N - 2 - i : ℕ) : ℝ) * meshStep D N := by
      rw [congr_arg (· - f (i + 1)) hfN.symm]
      dsimp [f]
      have hm : N - 2 - i = (N - 1) - (i + 1) := by omega
      rw [hm, Nat.cast_sub (by omega : i + 1 ≤ N - 1)]
      push_cast; ring
    by_cases h1 : i + 1 = j.val
    · have hite : ∀ ζ : ℝ, (if i + 1 = j.val then (ζ - f i) / (f (i + 1) - f i)
          else if i = j.val then (f (i + 1) - ζ) / (f (i + 1) - f i) else 0) =
          (ζ - f i) / (f (i + 1) - f i) := fun ζ ↦ by split_ifs; rfl
      simp_rw [hite]
      have hiteR : (if i + 1 = j.val then (hatLeftMoment (N - 1 - j.val) k : ℝ) else 0) +
          (if i = j.val then (hatRightMoment (N - 2 - j.val) k : ℝ) else 0) =
          (hatLeftMoment (N - 1 - j.val) k : ℝ) := by
        split_ifs <;> [omega; simp]
      rw [hiteR]
      have hm1 : N - 1 - i = N - 1 - j.val + 1 := by omega
      have hm2 : N - 2 - i = N - 1 - j.val := by omega
      rw [integral_sub_pow_mul_leftRamp D (f i) (f (i + 1)) k hlt, hdiff, hDfi, hDf1, hm1, hm2]
      push_cast [hatLeftMoment]
      have hh0 : meshStep D N ≠ 0 := hh.ne'
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
      field_simp; simp only [mul_pow]; ring
    · by_cases h2 : i = j.val
      · have hite : ∀ ζ : ℝ, (if i + 1 = j.val then (ζ - f i) / (f (i + 1) - f i)
            else if i = j.val then (f (i + 1) - ζ) / (f (i + 1) - f i) else 0) =
            (f (i + 1) - ζ) / (f (i + 1) - f i) := fun ζ ↦ by split_ifs; rfl
        simp_rw [hite]
        have hiteR : (if i + 1 = j.val then (hatLeftMoment (N - 1 - j.val) k : ℝ) else 0) +
            (if i = j.val then (hatRightMoment (N - 2 - j.val) k : ℝ) else 0) =
            (hatRightMoment (N - 2 - j.val) k : ℝ) := by
          split_ifs; simp
        rw [hiteR]
        have hm1 : N - 1 - i = N - 2 - j.val + 1 := by omega
        have hm2 : N - 2 - i = N - 2 - j.val := by omega
        rw [integral_sub_pow_mul_rightRamp D (f i) (f (i + 1)) k hlt, hdiff, hDfi, hDf1, hm1, hm2]
        push_cast [hatRightMoment]
        have hh0 : meshStep D N ≠ 0 := hh.ne'
        have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
        have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
        field_simp; simp only [mul_pow]; ring
      · have hite : ∀ ζ : ℝ, (if i + 1 = j.val then (ζ - f i) / (f (i + 1) - f i)
            else if i = j.val then (f (i + 1) - ζ) / (f (i + 1) - f i) else 0) = 0 := fun ζ ↦ by
          split_ifs; rfl
        simp_rw [hite, mul_zero, intervalIntegral.integral_zero]
        split_ifs; simp
  rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum]
  have hsum_ite :
      (∑ i ∈ Finset.range (N - 1),
        ((if i + 1 = j.val then (hatLeftMoment (N - 1 - j.val) k : ℝ) else 0) +
          (if i = j.val then (hatRightMoment (N - 2 - j.val) k : ℝ) else 0))) =
      ((if 0 < j.val then (hatLeftMoment (N - 1 - j.val) k : ℝ) else 0) +
        (if j.val + 1 < N then (hatRightMoment (N - 2 - j.val) k : ℝ) else 0)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases hj0 : 0 < j.val
      · simp only [hj0, ite_true]
        rw [Finset.sum_eq_single (j.val - 1)]
        · simp [show j.val - 1 + 1 = j.val by omega]
        · intro i _ hne; simp [show i + 1 ≠ j.val by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hj0, ite_false]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [show i + 1 ≠ j.val by omega]
    · by_cases hjN : j.val + 1 < N
      · simp only [hjN, ite_true]
        rw [Finset.sum_eq_single j.val]
        · simp
        · intro i _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hjN, ite_false]
        exact Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_range] at hi; simp [show i ≠ j.val by omega]
  have hite1 : (if 0 < j.val then (hatLeftMoment (N - 1 - j.val) k : ℝ) else 0) =
      ((if 0 < j.val then hatLeftMoment (N - 1 - j.val) k else 0 : ℚ) : ℝ) := by
    split_ifs <;> simp
  have hite2 : (if j.val + 1 < N then (hatRightMoment (N - 2 - j.val) k : ℝ) else 0) =
      ((if j.val + 1 < N then hatRightMoment (N - 2 - j.val) k else 0 : ℚ) : ℝ) := by
    split_ifs <;> simp
  rw [hsum_ite, hite1, hite2]
  simp only [hatBasisMoment, D, meshStep_eq]
  push_cast
  ring

theorem integral_exp_smul_mul_pwLinearBasis_sub_sum_abs_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R)
    {Dq : ℚ} (hD : 0 < Dq) {N : ℕ} (hN : 2 ≤ N)
    (K0 : ℕ) (hDR : (Dq : ℝ) * R < (K0 + 1 : ℝ))
    (a b : Fin n) (j : Fin N) :
    |(∫ ζ in (0 : ℝ)..(Dq : ℝ),
        NormedSpace.exp (((Dq : ℝ) - ζ) • A) a b * pwLinearBasis (Dq : ℝ) N j ζ) -
      ∑ k ∈ Finset.range K0, (hatBasisMoment Dq N j k : ℝ) * (A ^ k) a b| ≤
      (Dq : ℝ) * (((Dq : ℝ) * R) ^ K0 / (K0.factorial : ℝ) *
        ((K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - (Dq : ℝ) * R))) := by
  let D : ℝ := (Dq : ℝ)
  have hDpos : 0 < D := Rat.cast_pos.mpr hD
  let err := (D * R) ^ K0 / (K0.factorial : ℝ) * ((K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - D * R))
  have hpwC : ContinuousOn (fun ζ ↦ pwLinearBasis D N j ζ) (Set.Icc 0 D) := by
    simpa [Set.uIcc_of_le hDpos.le] using pwLinearBasis_continuousOn hDpos hN j
  have hint_exp : IntervalIntegrable
      (fun ζ ↦ NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ)
      MeasureTheory.volume 0 D := by
    have hcont : Continuous (fun ζ : ℝ ↦ NormedSpace.exp ((D - ζ) • A) a b) :=
      (continuous_exp_smul_entry A a b).comp (continuous_const.sub continuous_id)
    have hmul : ContinuousOn
        (fun ζ ↦ NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ) (Set.Icc 0 D) :=
      hcont.continuousOn.mul hpwC
    exact hmul.intervalIntegrable_of_Icc hDpos.le
  have hint_term : ∀ k ∈ Finset.range K0, IntervalIntegrable
      (fun ζ ↦ (((D - ζ) ^ k / (k.factorial : ℝ)) * (A ^ k) a b) * pwLinearBasis D N j ζ)
      MeasureTheory.volume 0 D := by
    intro k _
    have hcont : Continuous (fun ζ : ℝ ↦ ((D - ζ) ^ k / (k.factorial : ℝ)) * (A ^ k) a b) :=
      (((continuous_const.sub continuous_id).pow k).div_const _).mul continuous_const
    have hmul : ContinuousOn
        (fun ζ ↦ (((D - ζ) ^ k / (k.factorial : ℝ)) * (A ^ k) a b) * pwLinearBasis D N j ζ)
        (Set.Icc 0 D) :=
      hcont.continuousOn.mul hpwC
    exact hmul.intervalIntegrable_of_Icc hDpos.le
  have hint_sum : IntervalIntegrable
      (fun ζ ↦ ∑ k ∈ Finset.range K0,
        (((D - ζ) ^ k / (k.factorial : ℝ)) * (A ^ k) a b) * pwLinearBasis D N j ζ)
      MeasureTheory.volume 0 D := by
    convert IntervalIntegrable.sum (Finset.range K0) hint_term
    simp
  have hsum_int :
      (∫ ζ in (0 : ℝ)..D, ∑ k ∈ Finset.range K0,
        (((D - ζ) ^ k / (k.factorial : ℝ)) * (A ^ k) a b) * pwLinearBasis D N j ζ) =
      ∑ k ∈ Finset.range K0, (hatBasisMoment Dq N j k : ℝ) * (A ^ k) a b := by
    rw [intervalIntegral_finset_sum (Finset.range K0) _ hint_term]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrew : (fun ζ ↦ (((D - ζ) ^ k / (k.factorial : ℝ)) * (A ^ k) a b) *
        pwLinearBasis D N j ζ) =
        fun ζ ↦ (A ^ k) a b * (((D - ζ) ^ k / (k.factorial : ℝ)) * pwLinearBasis D N j ζ) := by
      ext ζ; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      integral_sub_pow_div_factorial_mul_pwLinearBasis hD hN j k, mul_comm]
  rw [← hsum_int, ← intervalIntegral.integral_sub hint_exp hint_sum]
  have hbound : ∀ ζ ∈ Set.uIoc (0 : ℝ) D,
      ‖(NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ) -
        ∑ k ∈ Finset.range K0,
          (((D - ζ) ^ k / (k.factorial : ℝ)) * (A ^ k) a b) * pwLinearBasis D N j ζ‖ ≤ err := by
    intro ζ hζ
    rw [Set.uIoc_of_le hDpos.le] at hζ
    rw [← Finset.sum_mul, ← sub_mul, Real.norm_eq_abs, abs_mul]
    have htail := exp_smul_entry_sub_sum_abs_le A R hR hA (t := D - ζ) (M := D)
      (by linarith [hζ.2]) (by linarith [hζ.1]) K0 hDR a b
    have hpw := pwLinearBasis_nonneg_le_one hDpos hN j ζ
    have hpw_abs : |pwLinearBasis D N j ζ| ≤ 1 := by
      rw [abs_of_nonneg hpw.1]; exact hpw.2
    calc |NormedSpace.exp ((D - ζ) • A) a b -
          ∑ k ∈ Finset.range K0, (D - ζ) ^ k / (k.factorial : ℝ) * (A ^ k) a b| *
        |pwLinearBasis D N j ζ|
      _ ≤ err * 1 := mul_le_mul htail hpw_abs (abs_nonneg _) (by dsimp [err]; positivity)
      _ = err := mul_one _
  calc |∫ ζ in (0 : ℝ)..D, _|
    _ = ‖∫ ζ in (0 : ℝ)..D, _‖ := (Real.norm_eq_abs _).symm
    _ ≤ err * |D - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = D * err := by rw [sub_zero, abs_of_pos hDpos]; ring

/-! ### 3. Subdivision Quadrature for Matrix Exponentials (`Ex2` & `Ex3`) -/

/-- Quadrature block $J_0(\delta) = \sum_{k\ge 0} \frac{\delta^{k+1}}{(k+1)!} A^k$. -/
noncomputable def subdivJ0 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ ∫ u in (0 : ℝ)..δ, NormedSpace.exp ((δ - u) • A) a b

/-- Moment block $J_1(\delta) = \sum_{k\ge 0} \frac{\delta^{k+2}}{(k+2)!} A^k$. -/
noncomputable def subdivJ1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ ∫ u in (0 : ℝ)..δ, (u / δ) * NormedSpace.exp ((δ - u) • A) a b

theorem exp_nat_smul_eq_pow {n : ℕ} (m : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp ((m : ℝ) • X) = NormedSpace.exp X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_smul, one_smul,
      Matrix.exp_add_of_commute _ _ (Commute.smul_left (Commute.refl X) (m : ℝ)), ih, pow_succ]

private lemma integral_sub_pow_zero_to_δ (δ : ℝ) (m : ℕ) :
    ∫ u in (0 : ℝ)..δ, (δ - u) ^ m = δ ^ (m + 1) / (m + 1 : ℝ) := by
  have hF : ∀ u ∈ Set.uIcc 0 δ,
      HasDerivAt (fun u ↦ -(δ - u) ^ (m + 1) / (m + 1 : ℝ)) ((δ - u) ^ m) u := fun u _ ↦ by
    refine (((hasDerivAt_sub_pow δ m u).neg).div_const (m + 1 : ℝ)).congr_deriv ?_
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((continuous_const.sub continuous_id).pow m).intervalIntegrable 0 δ)]
  ring

theorem subdivJ0_sub_sum_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (R : ℝ) (hR : 0 ≤ R) (hA : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (K0 : ℕ) (hδR : δ * R < (K0 + 1 : ℝ)) (a b : Fin n) :
    |subdivJ0 A δ a b -
        ∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 1).factorial : ℝ)) * (A ^ k) a b| ≤
      δ * ((δ * R) ^ K0 / (K0.factorial : ℝ) * ((K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - δ * R))) := by
  dsimp only [subdivJ0, Matrix.of_apply]
  have hint_exp : IntervalIntegrable
      (fun u ↦ NormedSpace.exp ((δ - u) • A) a b) MeasureTheory.volume 0 δ :=
    ((continuous_exp_smul_entry A a b).comp (continuous_const.sub continuous_id)).intervalIntegrable
      0 δ
  have hint_term : ∀ k ∈ Finset.range K0, IntervalIntegrable
      (fun u ↦ ((δ - u) ^ k / (k.factorial : ℝ)) * (A ^ k) a b) MeasureTheory.volume 0 δ :=
    fun k _ ↦ ((((continuous_const.sub continuous_id).pow k).div_const _).mul
      continuous_const).intervalIntegrable 0 δ
  have hint_sum : IntervalIntegrable
      (fun u ↦ ∑ k ∈ Finset.range K0, ((δ - u) ^ k / (k.factorial : ℝ)) * (A ^ k) a b)
      MeasureTheory.volume 0 δ := by
    convert IntervalIntegrable.sum (Finset.range K0) hint_term; simp
  have hsum_int :
      (∫ u in (0 : ℝ)..δ, ∑ k ∈ Finset.range K0,
        ((δ - u) ^ k / (k.factorial : ℝ)) * (A ^ k) a b) =
      ∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 1).factorial : ℝ)) * (A ^ k) a b := by
    rw [intervalIntegral_finset_sum (Finset.range K0) _ hint_term]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      integral_sub_pow_zero_to_δ δ k, Nat.factorial_succ]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [← hsum_int, ← intervalIntegral.integral_sub hint_exp hint_sum]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) δ,
      ‖NormedSpace.exp ((δ - u) • A) a b -
        ∑ k ∈ Finset.range K0, ((δ - u) ^ k / (k.factorial : ℝ)) * (A ^ k) a b‖ ≤
      ((δ * R) ^ K0 / (K0.factorial : ℝ) * ((K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - δ * R))) := by
    intro u hu
    rw [Set.uIoc_of_le hδ.le] at hu
    rw [Real.norm_eq_abs]
    exact exp_smul_entry_sub_sum_abs_le A R hR hA (t := δ - u) (M := δ)
      (by linarith [hu.2]) (by linarith [hu.1]) K0 hδR a b
  calc |∫ u in (0 : ℝ)..δ, _|
    _ = ‖∫ u in (0 : ℝ)..δ, _‖ := (Real.norm_eq_abs _).symm
    _ ≤ _ * |δ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = δ * _ := by rw [sub_zero, abs_of_pos hδ]; ring

theorem subdivJ1_sub_sum_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (R : ℝ) (hR : 0 ≤ R) (hA : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (K0 : ℕ) (hδR : δ * R < (K0 + 1 : ℝ)) (a b : Fin n) :
    |subdivJ1 A δ a b -
        ∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 2).factorial : ℝ)) * (A ^ k) a b| ≤
      δ * ((δ * R) ^ K0 / (K0.factorial : ℝ) * ((K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - δ * R))) := by
  dsimp only [subdivJ1, Matrix.of_apply]
  have hint_exp : IntervalIntegrable
      (fun u ↦ (u / δ) * NormedSpace.exp ((δ - u) • A) a b) MeasureTheory.volume 0 δ :=
    ((continuous_id.div_const δ).mul ((continuous_exp_smul_entry A a b).comp
      (continuous_const.sub continuous_id))).intervalIntegrable 0 δ
  have hint_term : ∀ k ∈ Finset.range K0, IntervalIntegrable
      (fun u ↦ (u / δ) * (((δ - u) ^ k / (k.factorial : ℝ)) * (A ^ k) a b))
      MeasureTheory.volume 0 δ :=
    fun k _ ↦ ((continuous_id.div_const δ).mul
      ((((continuous_const.sub continuous_id).pow k).div_const _).mul
        continuous_const)).intervalIntegrable 0 δ
  have hint_sum : IntervalIntegrable
      (fun u ↦ ∑ k ∈ Finset.range K0,
        (u / δ) * (((δ - u) ^ k / (k.factorial : ℝ)) * (A ^ k) a b))
      MeasureTheory.volume 0 δ := by
    convert IntervalIntegrable.sum (Finset.range K0) hint_term; simp
  have hsum_int :
      (∫ u in (0 : ℝ)..δ, ∑ k ∈ Finset.range K0,
        (u / δ) * (((δ - u) ^ k / (k.factorial : ℝ)) * (A ^ k) a b)) =
      ∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 2).factorial : ℝ)) * (A ^ k) a b := by
    rw [intervalIntegral_finset_sum (Finset.range K0) _ hint_term]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrew : (fun u ↦ (u / δ) * (((δ - u) ^ k / (k.factorial : ℝ)) * (A ^ k) a b)) =
        fun u ↦ ((A ^ k) a b / (δ * (k.factorial : ℝ))) * (u * (δ - u) ^ k) := by
      ext u; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have hcomp : ∫ u in (0 : ℝ)..δ, u * (δ - u) ^ k =
        δ ^ (k + 2) / ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
      have hrew2 : (fun u ↦ u * (δ - u) ^ k) = fun u ↦ δ * (δ - u) ^ k - (δ - u) ^ (k + 1) := by
        ext u; ring
      have hsub : (∫ u in (0 : ℝ)..δ, δ * (δ - u) ^ k - (δ - u) ^ (k + 1)) =
          (∫ u in (0 : ℝ)..δ, δ * (δ - u) ^ k) - ∫ u in (0 : ℝ)..δ, (δ - u) ^ (k + 1) :=
        intervalIntegral.integral_sub
          ((continuous_const.mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable
            0 δ)
          (((continuous_const.sub continuous_id).pow (k + 1)).intervalIntegrable 0 δ)
      rw [hrew2, hsub, intervalIntegral.integral_const_mul, integral_sub_pow_zero_to_δ δ k,
        integral_sub_pow_zero_to_δ δ (k + 1)]
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [hcomp, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have hδ0 : δ ≠ 0 := hδ.ne'
    push_cast
    field_simp
    ring
  rw [← hsum_int, ← intervalIntegral.integral_sub hint_exp hint_sum]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) δ,
      ‖(u / δ) * NormedSpace.exp ((δ - u) • A) a b -
        ∑ k ∈ Finset.range K0, (u / δ) * (((δ - u) ^ k / (k.factorial : ℝ)) * (A ^ k) a b)‖ ≤
      ((δ * R) ^ K0 / (K0.factorial : ℝ) * ((K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - δ * R))) := by
    intro u hu
    rw [Set.uIoc_of_le hδ.le] at hu
    rw [← Finset.mul_sum, ← mul_sub, Real.norm_eq_abs, abs_mul]
    have htail := exp_smul_entry_sub_sum_abs_le A R hR hA (t := δ - u) (M := δ)
      (by linarith [hu.2]) (by linarith [hu.1]) K0 hδR a b
    have hu0 : 0 ≤ u / δ := div_nonneg hu.1.le hδ.le
    have hu1 : u / δ ≤ 1 := (div_le_one hδ).2 hu.2
    rw [abs_of_nonneg hu0]
    calc (u / δ) * |_ - _|
      _ ≤ 1 * _ := mul_le_mul hu1 htail (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc |∫ u in (0 : ℝ)..δ, _|
    _ = ‖∫ u in (0 : ℝ)..δ, _‖ := (Real.norm_eq_abs _).symm
    _ ≤ _ * |δ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = δ * _ := by rw [sub_zero, abs_of_pos hδ]; ring

theorem exp_self_eq_pow_subdiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {D : ℝ} {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    let δ := meshStep D N / (L : ℝ)
    NormedSpace.exp (D • A) = NormedSpace.exp (δ • A) ^ ((N - 1) * L) := by
  intro δ
  rw [← exp_nat_smul_eq_pow]
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ N)
  have hEq : (((N - 1) * L : ℕ) : ℝ) • (δ • A) = D • A := by
    rw [smul_smul]
    congr 1
    dsimp [δ]; rw [meshStep_eq]
    push_cast
    rw [hNcast]
    field_simp
  rw [hEq]

private lemma integral_exp_sub_ramp_subdiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {D : ℝ} {N L : ℕ} (hD : 0 < D) (hN : 2 ≤ N) (hL : 1 ≤ L)
    (i : ℕ) (hi : i + 1 < N) (isLeft : Bool) (a b : Fin n) :
    let h := meshStep D N
    let δ := h / (L : ℝ)
    let Eδ := NormedSpace.exp (δ • A)
    let J0 := subdivJ0 A δ
    let J1 := subdivJ1 A δ
    (∫ ζ in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h),
        NormedSpace.exp ((D - ζ) • A) a b *
          (if isLeft then (ζ - (i : ℝ) * h) / h else (((i + 1 : ℕ) : ℝ) * h - ζ) / h)) =
      ∑ r ∈ Finset.range L,
        ∑ c : Fin n,
          (Eδ ^ ((N - 2 - i) * L + (L - 1 - r))) a c *
            (if isLeft then
              ((r : ℝ) / (L : ℝ)) * J0 c b + (1 / (L : ℝ)) * J1 c b
            else
              (((L - r : ℕ) : ℝ) / (L : ℝ)) * J0 c b - (1 / (L : ℝ)) * J1 c b) := by
  intro h δ Eδ J0 J1
  have hh : 0 < h := meshStep_pos hD hN
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hδpos : 0 < δ := div_pos hh hLpos
  let g : ℕ → ℝ := fun r ↦ (i : ℝ) * h + (r : ℝ) * δ
  have hg0 : g 0 = (i : ℝ) * h := by simp [g]
  have hgL : g L = ((i + 1 : ℕ) : ℝ) * h := by
    dsimp [g, δ]
    have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
    push_cast
    field_simp
  have hint_all : IntervalIntegrable
      (fun ζ ↦ NormedSpace.exp ((D - ζ) • A) a b *
        (if isLeft then (ζ - (i : ℝ) * h) / h else (((i + 1 : ℕ) : ℝ) * h - ζ) / h))
      MeasureTheory.volume ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) := by
    have hcontE : Continuous (fun ζ : ℝ ↦ NormedSpace.exp ((D - ζ) • A) a b) :=
      (continuous_exp_smul_entry A a b).comp (continuous_const.sub continuous_id)
    have hcontR : Continuous (fun ζ : ℝ ↦
        if isLeft then (ζ - (i : ℝ) * h) / h else (((i + 1 : ℕ) : ℝ) * h - ζ) / h) := by
      cases isLeft <;> [exact (continuous_const.sub continuous_id).div_const h;
        exact (continuous_id.sub continuous_const).div_const h]
    exact (hcontE.mul hcontR).intervalIntegrable _ _
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (n := L) (a := g)
    (f := fun ζ ↦ NormedSpace.exp ((D - ζ) • A) a b *
      (if isLeft then (ζ - (i : ℝ) * h) / h else (((i + 1 : ℕ) : ℝ) * h - ζ) / h))
    fun r hr ↦ hint_all.mono_set (by
      have hgr_le : g r ≤ g (r + 1) := by
        dsimp [g]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hδpos.le) _
      have hi_le : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hh.le
      rw [Set.uIcc_of_le hgr_le, Set.uIcc_of_le hi_le]
      refine Set.Icc_subset_Icc (by dsimp [g]; nlinarith) ?_
      rw [← hgL]
      dsimp [g]
      have hrL : ((r + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hr
      nlinarith)
  rw [hg0, hgL] at hsplit
  rw [← hsplit]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hshift : (∫ ζ in g r..g (r + 1),
      NormedSpace.exp ((D - ζ) • A) a b *
        (if isLeft then (ζ - (i : ℝ) * h) / h else (((i + 1 : ℕ) : ℝ) * h - ζ) / h)) =
      ∫ u in (0 : ℝ)..δ,
        NormedSpace.exp ((D - (g r + u)) • A) a b *
          (if isLeft then (g r + u - (i : ℝ) * h) / h
           else (((i + 1 : ℕ) : ℝ) * h - (g r + u)) / h) := by
    have hgr : g (r + 1) = g r + δ := by dsimp [g]; push_cast; ring
    rw [hgr]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun ζ ↦ NormedSpace.exp ((D - ζ) • A) a b *
        (if isLeft then (ζ - (i : ℝ) * h) / h else (((i + 1 : ℕ) : ℝ) * h - ζ) / h))
      (g r) (a := 0) (b := δ)
    simpa [add_zero] using hcomp.symm
  rw [hshift]
  let m : ℕ := (N - 2 - i) * L + (L - 1 - r)
  have hD_eq : ∀ u : ℝ, (D - (g r + u)) • A = (m : ℝ) • (δ • A) + (δ - u) • A := by
    intro u
    rw [smul_smul, ← add_smul]
    congr 1
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
    have hD_prod : D = ((N - 1 : ℕ) : ℝ) * ((L : ℝ) * δ) := by
      dsimp [δ, h]; rw [meshStep_eq]
      have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ N)
      rw [this]
      field_simp
    have hm_cast : (m : ℝ) = (((N - 1 : ℕ) : ℝ) - ((i : ℝ) + 1)) * (L : ℝ) +
        ((L : ℝ) - 1 - (r : ℝ)) := by
      dsimp [m]
      have hm1 : N - 2 - i = N - 1 - (i + 1) := by omega
      have h1 : i + 1 ≤ N - 1 := by omega
      have hN2 : ((N - 2 - i : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) - ((i : ℝ) + 1) := by
        rw [hm1, Nat.cast_sub h1]
        push_cast; ring
      have hL1r : ((L - 1 - r : ℕ) : ℝ) = (L : ℝ) - 1 - (r : ℝ) := by
        rw [Nat.cast_sub (by omega : r ≤ L - 1), Nat.cast_sub hL]
        push_cast; ring
      push_cast
      rw [hN2, hL1r]
    have hgi : g r = ((i : ℝ) * (L : ℝ) + (r : ℝ)) * δ := by
      dsimp [g, δ]; field_simp
    rw [hD_prod, hgi, hm_cast]
    ring
  have hexp_split : ∀ u : ℝ, NormedSpace.exp ((D - (g r + u)) • A) a b =
      ∑ c : Fin n, (Eδ ^ m) a c * NormedSpace.exp ((δ - u) • A) c b := by
    intro u
    rw [hD_eq u]
    have hcomm : Commute ((m : ℝ) • (δ • A)) ((δ - u) • A) := by
      rw [smul_smul]
      exact ((Commute.refl A).smul_left _).smul_right _
    rw [Matrix.exp_add_of_commute _ _ hcomm, exp_nat_smul_eq_pow]
    change (Eδ ^ m * NormedSpace.exp ((δ - u) • A)) a b = _
    rw [Matrix.mul_apply]
  have hsub_eq : (fun u ↦ NormedSpace.exp ((D - (g r + u)) • A) a b *
      (if isLeft then (g r + u - (i : ℝ) * h) / h
       else (((i + 1 : ℕ) : ℝ) * h - (g r + u)) / h)) =
      fun u ↦ ∑ c : Fin n, (Eδ ^ m) a c *
        (if isLeft then
          ((r : ℝ) / (L : ℝ)) * NormedSpace.exp ((δ - u) • A) c b +
          (1 / (L : ℝ)) * ((u / δ) * NormedSpace.exp ((δ - u) • A) c b)
        else
          (((L - r : ℕ) : ℝ) / (L : ℝ)) * NormedSpace.exp ((δ - u) • A) c b -
          (1 / (L : ℝ)) * ((u / δ) * NormedSpace.exp ((δ - u) • A) c b)) := by
    ext u
    rw [hexp_split u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
    have hh0 : h ≠ 0 := hh.ne'
    have hδ0 : δ ≠ 0 := hδpos.ne'
    have hLrcast : ((L - r : ℕ) : ℝ) = (L : ℝ) - (r : ℝ) := by
      exact_mod_cast Nat.cast_sub hr.le
    cases isLeft <;> dsimp [g, δ] <;> [rw [hLrcast]; skip] <;>
      · push_cast; field_simp; ring
  rw [hsub_eq]
  have hint_E : ∀ c : Fin n, IntervalIntegrable
      (fun u ↦ NormedSpace.exp ((δ - u) • A) c b) MeasureTheory.volume 0 δ := by
    intro c
    exact ((continuous_exp_smul_entry A c b).comp
      (continuous_const.sub continuous_id)).intervalIntegrable 0 δ
  have hint_uE : ∀ c : Fin n, IntervalIntegrable
      (fun u ↦ (u / δ) * NormedSpace.exp ((δ - u) • A) c b) MeasureTheory.volume 0 δ := by
    intro c
    exact ((continuous_id.div_const δ).mul ((continuous_exp_smul_entry A c b).comp
      (continuous_const.sub continuous_id))).intervalIntegrable 0 δ
  rw [intervalIntegral_finset_sum Finset.univ _ fun c _ ↦ by
    cases isLeft
    · exact (((hint_E c).const_mul _).sub ((hint_uE c).const_mul _)).const_mul _
    · exact (((hint_E c).const_mul _).add ((hint_uE c).const_mul _)).const_mul _]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  cases isLeft <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [intervalIntegral.integral_sub ((hint_E c).const_mul _) ((hint_uE c).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  · rw [intervalIntegral.integral_add ((hint_E c).const_mul _) ((hint_uE c).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl

theorem integral_exp_sub_mul_pwLinearBasis_eq_subdiv {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {D : ℝ} {N L : ℕ}
    (hD : 0 < D) (hN : 2 ≤ N) (hL : 1 ≤ L) (a b : Fin n) (j : Fin N) :
    let δ := meshStep D N / (L : ℝ)
    let Eδ := NormedSpace.exp (δ • A)
    let J0 := subdivJ0 A δ
    let J1 := subdivJ1 A δ
    (∫ ζ in (0 : ℝ)..D, NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ) =
      (if 0 < j.val then
        ∑ r ∈ Finset.range L, ∑ c : Fin n,
          (Eδ ^ ((N - 1 - j.val) * L + (L - 1 - r))) a c *
            (((r : ℝ) / (L : ℝ)) * J0 c b + (1 / (L : ℝ)) * J1 c b)
      else 0) +
      (if j.val + 1 < N then
        ∑ r ∈ Finset.range L, ∑ c : Fin n,
          (Eδ ^ ((N - 2 - j.val) * L + (L - 1 - r))) a c *
            ((((L - r : ℕ) : ℝ) / (L : ℝ)) * J0 c b - (1 / (L : ℝ)) * J1 c b)
      else 0) := by
  intro δ Eδ J0 J1
  let h := meshStep D N
  have hh : 0 < h := meshStep_pos hD hN
  have hcontE : Continuous (fun ζ : ℝ ↦ NormedSpace.exp ((D - ζ) • A) a b) :=
    (continuous_exp_smul_entry A a b).comp (continuous_const.sub continuous_id)
  have hpwC : ContinuousOn (fun ζ ↦ pwLinearBasis D N j ζ) (Set.Icc 0 D) := by
    simpa [Set.uIcc_of_le hD.le] using pwLinearBasis_continuousOn hD hN j
  have hint_all : IntervalIntegrable
      (fun ζ ↦ NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ)
      MeasureTheory.volume 0 D := by
    have hmul : ContinuousOn
        (fun ζ ↦ NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ) (Set.Icc 0 D) :=
      hcontE.continuousOn.mul hpwC
    exact hmul.intervalIntegrable_of_Icc hD.le
  let f : ℕ → ℝ := fun i ↦ (i : ℝ) * h
  have hf0 : f 0 = 0 := by simp [f]
  have hfN : f (N - 1) = D := by
    simp only [f, h, meshStep_eq]
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ N)
    rw [hNcast]
    field_simp
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (n := N - 1) (a := f)
    (f := fun ζ ↦ NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ)
    fun i hi ↦ hint_all.mono_set (by
      have hfi : f i ≤ f (i + 1) := by
        dsimp [f]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hh.le
      rw [Set.uIcc_of_le hfi, Set.uIcc_of_le hD.le]
      refine Set.Icc_subset_Icc (by dsimp [f]; positivity) ?_
      rw [← hfN]
      dsimp [f]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i + 1 ≤ N - 1 by omega)) hh.le)
  rw [hf0, hfN] at hsplit
  rw [← hsplit]
  have hcell : ∀ i ∈ Finset.range (N - 1),
      (∫ ζ in f i..f (i + 1), NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ) =
        (if i + 1 = j.val then
          ∑ r ∈ Finset.range L, ∑ c : Fin n,
            (Eδ ^ ((N - 2 - i) * L + (L - 1 - r))) a c *
              (((r : ℝ) / (L : ℝ)) * J0 c b + (1 / (L : ℝ)) * J1 c b)
        else 0) +
        (if i = j.val then
          ∑ r ∈ Finset.range L, ∑ c : Fin n,
            (Eδ ^ ((N - 2 - i) * L + (L - 1 - r))) a c *
              ((((L - r : ℕ) : ℝ) / (L : ℝ)) * J0 c b - (1 / (L : ℝ)) * J1 c b)
        else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : i + 1 < N := by omega
    have hlt : f i < f (i + 1) := by
      dsimp [f]
      have : (i : ℝ) < ((i + 1 : ℕ) : ℝ) := by norm_cast; omega
      exact mul_lt_mul_of_pos_right this hh
    have hdiff : f (i + 1) - f i = h := by
      dsimp [f]; push_cast; ring
    have hae : ∀ᵐ ζ ∂MeasureTheory.volume, ζ ∈ Set.uIoc (f i) (f (i + 1)) →
        NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ =
          NormedSpace.exp ((D - ζ) • A) a b *
            (if i + 1 = j.val then (ζ - (i : ℝ) * h) / h
             else if i = j.val then (((i + 1 : ℕ) : ℝ) * h - ζ) / h
             else 0) := by
      have hne : ∀ᵐ ζ ∂MeasureTheory.volume, ζ ≠ f (i + 1) :=
        MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [hne] with ζ hζne hζmem
      rw [Set.uIoc_of_le hlt.le] at hζmem
      have hmem_oo : ζ ∈ Set.Ioo (f i) (f (i + 1)) := ⟨hζmem.1, lt_of_le_of_ne hζmem.2 hζne⟩
      have hpw := pwLinearBasis_eqOn_Ioo hD hN j i hi' hmem_oo
      dsimp only at hpw
      rw [hpw]
    rw [intervalIntegral.integral_congr_ae hae]
    by_cases h1 : i + 1 = j.val
    · have hite : ∀ ζ : ℝ, (if i + 1 = j.val then (ζ - (i : ℝ) * h) / h
          else if i = j.val then (((i + 1 : ℕ) : ℝ) * h - ζ) / h else 0) =
          (ζ - (i : ℝ) * h) / h := fun ζ ↦ by split_ifs; rfl
      simp_rw [hite]
      suffices hL' : (∫ ζ in f i..f (i + 1), NormedSpace.exp ((D - ζ) • A) a b *
          ((ζ - (i : ℝ) * h) / h)) =
          ∑ r ∈ Finset.range L, ∑ c : Fin n,
            (Eδ ^ ((N - 2 - i) * L + (L - 1 - r))) a c *
              (((r : ℝ) / (L : ℝ)) * J0 c b + (1 / (L : ℝ)) * J1 c b) by
        rw [hL']; split_ifs <;> [omega; simp]
      have hl := integral_exp_sub_ramp_subdiv A hD hN hL i hi' true a b
      simp only [ite_true] at hl
      simpa [f, h, Eδ, J0, J1] using hl
    · by_cases h2 : i = j.val
      · have hite : ∀ ζ : ℝ, (if i + 1 = j.val then (ζ - (i : ℝ) * h) / h
            else if i = j.val then (((i + 1 : ℕ) : ℝ) * h - ζ) / h else 0) =
            (((i + 1 : ℕ) : ℝ) * h - ζ) / h := fun ζ ↦ by split_ifs; rfl
        simp_rw [hite]
        suffices hR' : (∫ ζ in f i..f (i + 1), NormedSpace.exp ((D - ζ) • A) a b *
            ((((i + 1 : ℕ) : ℝ) * h - ζ) / h)) =
            ∑ r ∈ Finset.range L, ∑ c : Fin n,
              (Eδ ^ ((N - 2 - i) * L + (L - 1 - r))) a c *
                ((((L - r : ℕ) : ℝ) / (L : ℝ)) * J0 c b - (1 / (L : ℝ)) * J1 c b) by
          rw [hR']; split_ifs; simp
        have hr' := integral_exp_sub_ramp_subdiv A hD hN hL i hi' false a b
        simp only [Bool.false_eq_true, ite_false] at hr'
        simpa [f, h, Eδ, J0, J1] using hr'
      · have hite : ∀ ζ : ℝ, (if i + 1 = j.val then (ζ - (i : ℝ) * h) / h
            else if i = j.val then (((i + 1 : ℕ) : ℝ) * h - ζ) / h else 0) = 0 := fun ζ ↦ by
          split_ifs; rfl
        simp_rw [hite, mul_zero, intervalIntegral.integral_zero]
        split_ifs; simp
  rw [Finset.sum_congr rfl hcell, Finset.sum_add_distrib]
  congr 1
  · by_cases hj0 : 0 < j.val
    · simp only [hj0, ite_true]
      rw [Finset.sum_eq_single (j.val - 1)]
      · simp [show j.val - 1 + 1 = j.val by omega,
          show N - 2 - (j.val - 1) = N - 1 - j.val by omega]
      · intro i _ hne
        simp [show i + 1 ≠ j.val by omega]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hj0, ite_false]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [show i + 1 ≠ j.val by omega]
  · by_cases hjN : j.val + 1 < N
    · simp only [hjN, ite_true]
      rw [Finset.sum_eq_single j.val]
      · simp
      · intro i _ hne
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hjN, ite_false]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [show i ≠ j.val by omega]

/-! ### 4. Fast `Mat3Z` / Integer-Gram Verification Helpers -/

/-- Integer $3 \times 3$ matrix. -/ structure Mat3Z where
  /-- Matrix entry $(0, 0)$. -/ m00 : Int
  /-- Matrix entry $(0, 1)$. -/ m01 : Int
  /-- Matrix entry $(0, 2)$. -/ m02 : Int
  /-- Matrix entry $(1, 0)$. -/ m10 : Int
  /-- Matrix entry $(1, 1)$. -/ m11 : Int
  /-- Matrix entry $(1, 2)$. -/ m12 : Int
  /-- Matrix entry $(2, 0)$. -/ m20 : Int
  /-- Matrix entry $(2, 1)$. -/ m21 : Int
  /-- Matrix entry $(2, 2)$. -/ m22 : Int

instance : DecidableEq Mat3Z := fun a b ↦
  match a, b with
  | ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩,
    ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22⟩ =>
    if h : a00 = b00 ∧ a01 = b01 ∧ a02 = b02 ∧ a10 = b10 ∧ a11 = b11 ∧
        a12 = b12 ∧ a20 = b20 ∧ a21 = b21 ∧ a22 = b22 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)
    else
      isFalse (fun heq ↦ by cases heq; exact h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Identity $3 \times 3$ matrix. -/ @[expose] def Mat3Z.one : Mat3Z := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩
/-- Zero $3 \times 3$ matrix. -/ @[expose] def Mat3Z.zero : Mat3Z := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Integer $3 \times 3$ matrix product. -/ @[expose] def Mat3Z.mul (X Y : Mat3Z) : Mat3Z :=
  ⟨X.m00 * Y.m00 + X.m01 * Y.m10 + X.m02 * Y.m20, X.m00 * Y.m01 + X.m01 * Y.m11 + X.m02 * Y.m21,
   X.m00 * Y.m02 + X.m01 * Y.m12 + X.m02 * Y.m22, X.m10 * Y.m00 + X.m11 * Y.m10 + X.m12 * Y.m20,
   X.m10 * Y.m01 + X.m11 * Y.m11 + X.m12 * Y.m21, X.m10 * Y.m02 + X.m11 * Y.m12 + X.m12 * Y.m22,
   X.m20 * Y.m00 + X.m21 * Y.m10 + X.m22 * Y.m20, X.m20 * Y.m01 + X.m21 * Y.m11 + X.m22 * Y.m21,
   X.m20 * Y.m02 + X.m21 * Y.m12 + X.m22 * Y.m22⟩

/-- Linear combination $X + c Y$. -/ @[expose] def Mat3Z.addScale (X Y : Mat3Z) (c : Int) : Mat3Z :=
  ⟨X.m00 + c * Y.m00, X.m01 + c * Y.m01, X.m02 + c * Y.m02,
   X.m10 + c * Y.m10, X.m11 + c * Y.m11, X.m12 + c * Y.m12,
   X.m20 + c * Y.m20, X.m21 + c * Y.m21, X.m22 + c * Y.m22⟩

/-- Entry $(i, j)$ of `Mat3Z`. -/ @[expose] def Mat3Z.entry (M : Mat3Z) : Fin 3 → Fin 3 → Int
  | 0, 0 => M.m00 | 0, 1 => M.m01 | 0, 2 => M.m02
  | 1, 0 => M.m10 | 1, 1 => M.m11 | 1, 2 => M.m12
  | 2, 0 => M.m20 | 2, 1 => M.m21 | 2, 2 => M.m22

/-- Real matrix of `M`. -/ @[expose] def Mat3Z.toMatrix (M : Mat3Z) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (M.entry i j : ℝ)

theorem Mat3Z.toMatrix_one : Mat3Z.one.toMatrix = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mat3Z.one, Mat3Z.toMatrix, Mat3Z.entry]
theorem Mat3Z.toMatrix_zero : Mat3Z.zero.toMatrix = (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mat3Z.zero, Mat3Z.toMatrix, Mat3Z.entry]
theorem Mat3Z.toMatrix_mul (X Y : Mat3Z) : (X.mul Y).toMatrix = X.toMatrix * Y.toMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mat3Z.mul, Mat3Z.toMatrix, Mat3Z.entry, Matrix.mul_apply, Fin.sum_univ_three]
theorem Mat3Z.toMatrix_addScale (X Y : Mat3Z) (c : Int) :
    (X.addScale Y c).toMatrix = X.toMatrix + (c : ℝ) • Y.toMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mat3Z.addScale, Mat3Z.toMatrix, Mat3Z.entry]

/-- Checks consecutive powers of `A`. -/ @[expose] def isPowList (A cur : Mat3Z) : List Mat3Z → Bool
  | [] => true
  | x :: xs => decide (cur = x) && isPowList A (Mat3Z.mul x A) xs

/-- Checks prefix sums for `Mat3Z` lists. -/
@[expose] def isMatSumList (cur : Mat3Z) : List Int → List Mat3Z → List Mat3Z → Bool
  | t :: ts, p :: ps, s :: ss =>
    decide (Mat3Z.addScale cur p t = s) && isMatSumList s ts ps ss
  | [], [], [] => true
  | _, _, _ => false

/-- Checks Taylor scalar bounds. -/ @[expose] def checkTaylorCoeffs (S mulNum mulDen : Int) :
    Nat → Int → Int → Int → List Int → Bool
  | _, _, _, _, [] => true
  | step, fact, pnum, pden, t :: ts =>
    let den := fact * pden
    let diff := t * den - S * pnum
    decide (-den ≤ diff && diff ≤ den) &&
      checkTaylorCoeffs S mulNum mulDen (step + 1) (fact * Int.ofNat step)
        (pnum * mulNum) (pden * mulDen) ts

private lemma toMatrix_pow_aux (A cur : Mat3Z) (ps : List Mat3Z)
    (h : isPowList A cur ps = true) (k : ℕ) (hk : k < ps.length) :
    (ps.get ⟨k, hk⟩).toMatrix = cur.toMatrix * A.toMatrix ^ k := by
  induction ps generalizing cur k with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [isPowList, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero =>
      simp [← h.1]
    | succ k =>
      have hk' : k < xs.length := by simpa using hk
      simpa [pow_succ', Matrix.mul_assoc, Mat3Z.toMatrix_mul, h.1] using
        ih (x.mul A) h.2 k hk'

theorem toMatrix_pow_of_isPowList (A : Mat3Z) (ps : List Mat3Z)
    (h : isPowList A Mat3Z.one ps = true) (k : ℕ) (hk : k < ps.length) :
    (ps.get ⟨k, hk⟩).toMatrix = A.toMatrix ^ k := by
  simpa [Mat3Z.toMatrix_one] using toMatrix_pow_aux A Mat3Z.one ps h k hk

private lemma isMatSumList_length {cur : Mat3Z} {ts : List Int} {ps ss : List Mat3Z}
    (h : isMatSumList cur ts ps ss = true) :
    ts.length = ps.length ∧ ss.length = ps.length := by
  induction ts generalizing cur ps ss with
  | nil => cases ps <;> cases ss <;> simp [isMatSumList] at h ⊢
  | cons t ts ih =>
    rcases ps with _ | ⟨p, ps⟩ <;> rcases ss with _ | ⟨s, ss⟩ <;>
      simp only [isMatSumList, Bool.and_eq_true, decide_eq_true_eq] at h <;>
      first | exact absurd h (by decide) | (obtain ⟨h1, h2⟩ := ih h.2; simp [h1, h2])

private lemma list_getD_eq_get_of_lt {α : Type*} (l : List α) (d : α) (k : ℕ)
    (hk : k < l.length) : l.getD k d = l.get ⟨k, hk⟩ := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => rw [List.getD_cons_succ, ih k (by simpa using hk)]; rfl

private lemma isMatSumList_eq_aux (cur : Mat3Z) (ts : List Int) (ps ss : List Mat3Z)
    (h : isMatSumList cur ts ps ss = true) (hne : ss ≠ []) :
    (ss.getLast hne).toMatrix = cur.toMatrix +
      ∑ k ∈ Finset.range ts.length, (ts.getD k 0 : ℝ) • (ps.getD k Mat3Z.zero).toMatrix := by
  induction ts generalizing cur ps ss with
  | nil =>
    cases ps <;> cases ss <;> simp [isMatSumList] at h
    exact absurd rfl hne
  | cons t ts ih =>
    rcases ps with _ | ⟨p, ps⟩ <;> rcases ss with _ | ⟨s, ss⟩ <;>
      simp only [isMatSumList, Bool.and_eq_true, decide_eq_true_eq] at h <;>
      try exact absurd h (by decide)
    rcases ss with _ | ⟨s2, ss2⟩
    · cases ts <;> cases ps <;> simp [isMatSumList] at h
      simp [← h, Mat3Z.toMatrix_addScale]
    · have hsne : (s2 :: ss2) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hsne, ih s ps (s2 :: ss2) h.2 hsne, ← h.1, Mat3Z.toMatrix_addScale,
        List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]; abel

theorem isMatSumList_last_eq {ts : List Int} {ps ss : List Mat3Z}
    (h : isMatSumList Mat3Z.zero ts ps ss = true) (hne : ss ≠ []) :
    (ss.getLast hne).toMatrix =
      ∑ k ∈ Finset.range ts.length,
        (ts.getD k 0 : ℝ) • (ps.getD k Mat3Z.zero).toMatrix := by
  simpa [Mat3Z.toMatrix_zero] using isMatSumList_eq_aux Mat3Z.zero ts ps ss h hne

theorem checkTaylorCoeffs_abs_le (S mulNum mulDen : Int) (hS : 0 < S)
    (hmulDen : 0 < mulDen) (step0 : Nat) (hstep0 : 1 ≤ step0) (fact0 pnum0 pden0 : Int)
    (hfact0 : 0 < fact0) (hpden0 : 0 < pden0) (ts : List Int)
    (hchk : checkTaylorCoeffs S mulNum mulDen step0 fact0 pnum0 pden0 ts = true)
    (k : ℕ) (hk : k < ts.length) :
    |((ts.get ⟨k, hk⟩ : ℝ) / (S : ℝ)) -
      ((pnum0 : ℝ) * (mulNum : ℝ) ^ k) /
        (((fact0 : ℝ) * ∏ j ∈ Finset.range k, ((step0 + j : ℕ) : ℝ)) *
          ((pden0 : ℝ) * (mulDen : ℝ) ^ k))| ≤ (S : ℝ)⁻¹ := by
  induction ts generalizing step0 fact0 pnum0 pden0 k with
  | nil => simp at hk
  | cons t ts ih =>
    simp only [checkTaylorCoeffs, Bool.and_eq_true, decide_eq_true_eq] at hchk
    cases k with
    | zero =>
      simp only [List.get_eq_getElem, List.getElem_cons_zero, pow_zero, mul_one,
        Finset.range_zero, Finset.prod_empty]
      have hden_pos : (0 : ℝ) < (fact0 : ℝ) * (pden0 : ℝ) := by positivity
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
      have hle : |((t : ℝ) * ((fact0 : ℝ) * (pden0 : ℝ)) - (S : ℝ) * (pnum0 : ℝ))| ≤
          (fact0 : ℝ) * (pden0 : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hchk.1.1, by exact_mod_cast hchk.1.2⟩
      have heq : (t : ℝ) / (S : ℝ) - (pnum0 : ℝ) / ((fact0 : ℝ) * (pden0 : ℝ)) =
          ((t : ℝ) * ((fact0 : ℝ) * (pden0 : ℝ)) - (S : ℝ) * (pnum0 : ℝ)) /
            ((S : ℝ) * ((fact0 : ℝ) * (pden0 : ℝ))) := by
        field_simp
      rw [heq, abs_div, abs_of_pos (mul_pos hS_pos hden_pos),
        div_le_iff₀ (mul_pos hS_pos hden_pos)]
      calc _
        _ ≤ (fact0 : ℝ) * (pden0 : ℝ) := hle
        _ = (S : ℝ)⁻¹ * ((S : ℝ) * ((fact0 : ℝ) * (pden0 : ℝ))) := by field_simp
    | succ k =>
      have hstep0_int : (0 : Int) < Int.ofNat step0 := Int.natCast_pos.mpr hstep0
      have hfact_pos : 0 < fact0 * Int.ofNat step0 := mul_pos hfact0 hstep0_int
      have hpden_pos : 0 < pden0 * mulDen := mul_pos hpden0 hmulDen
      have hk' : k < ts.length := by simpa using hk
      have ih' := ih (step0 + 1) (by omega) (fact0 * Int.ofNat step0)
        (pnum0 * mulNum) (pden0 * mulDen) hfact_pos hpden_pos hchk.2 k hk'
      refine ih'.trans_eq' ?_
      congr 2
      have hprod : (∏ j ∈ Finset.range k, ((step0 + 1 + j : ℕ) : ℝ)) =
          ∏ j ∈ Finset.range k, ((step0 + (j + 1) : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [Nat.add_right_comm, Nat.add_assoc]
      simp only [Finset.prod_range_succ', hprod]
      have hso : ((Int.ofNat step0 : Int) : ℝ) = (step0 : ℝ) := by simp
      push_cast
      rw [hso]
      ring

private lemma factorial_add_eq_prod (shift k : ℕ) :
    ((k + shift).factorial : ℝ) =
      (shift.factorial : ℝ) * ∏ j ∈ Finset.range k, ((shift + 1 + j : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.succ_add, Nat.factorial_succ]
    have hprod : (∏ j ∈ Finset.range k, ((shift + 1 + j : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range k, ((shift : ℝ) + 1 + (j : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    push_cast
    rw [ih, hprod]
    ring

theorem mat3Z_taylorSum_sub_abs_le {A_z : Mat3Z} {c_A : ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA_eq : A = c_A • A_z.toMatrix)
    (ps : List Mat3Z) (hps : isPowList A_z Mat3Z.one ps = true)
    (S mulNum mulDen : Int) (hS : 0 < S) (hmulDen : 0 < mulDen)
    (factShift powShift : Nat) (pnum0 pden0 : Int) (hpden0 : 0 < pden0)
    (ts : List Int) (ss : List Mat3Z) (hne : ss ≠ [])
    (hchk : checkTaylorCoeffs S mulNum mulDen (factShift + 1)
      (factShift.factorial : Int) pnum0 pden0 ts = true)
    (hsum : isMatSumList Mat3Z.zero ts ps ss = true)
    (K0 : ℕ) (hlen : ts.length = K0)
    (δ : ℝ) (hδc : δ * c_A = (mulNum : ℝ) / (mulDen : ℝ))
    (h0 : (pnum0 : ℝ) / (pden0 : ℝ) = δ ^ powShift)
    (M_Az : ℝ) (hM0 : 0 ≤ M_Az)
    (hMAz : ∀ i : Fin 3, ∑ j : Fin 3, |A_z.toMatrix i j| ≤ M_Az)
    (a b : Fin 3) :
    |((ss.getLast hne).toMatrix a b / (S : ℝ)) -
      ∑ k ∈ Finset.range K0,
        (δ ^ (k + powShift) / ((k + factShift).factorial : ℝ)) * (A ^ k) a b| ≤
      (S : ℝ)⁻¹ * ∑ k ∈ Finset.range K0, M_Az ^ k := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hfact_pos : (0 : Int) < (factShift.factorial : Int) := by
    exact_mod_cast Nat.factorial_pos factShift
  have hpowZ := pow_entry_abs_le_of_rowAbsSum A_z.toMatrix M_Az hMAz hM0
  have hlen_p : K0 ≤ ps.length := by
    rw [← hlen, ← (isMatSumList_length hsum).1]
  have hlast := isMatSumList_last_eq hsum hne
  have hL : ((ss.getLast hne).toMatrix a b / (S : ℝ)) =
      ∑ k ∈ Finset.range K0,
        ((ts.getD k 0 : ℝ) / (S : ℝ)) * (A_z.toMatrix ^ k) a b := by
    rw [hlast, hlen]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hkps : k < ps.length := lt_of_lt_of_le hk hlen_p
    rw [list_getD_eq_get_of_lt ps Mat3Z.zero k hkps,
      toMatrix_pow_of_isPowList A_z ps hps k hkps]
    ring
  rw [hL, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_ts : k < ts.length := by omega
  rw [list_getD_eq_get_of_lt ts 0 k hk_ts]
  have hcoeff := checkTaylorCoeffs_abs_le S mulNum mulDen hS hmulDen (factShift + 1)
    (by omega) (factShift.factorial : Int) pnum0 pden0 hfact_pos hpden0 ts hchk k hk_ts
  have hAk : (A ^ k) a b = c_A ^ k * (A_z.toMatrix ^ k) a b := by
    rw [hA_eq, smul_pow]; rfl
  have hterm_eq :
      (δ ^ (k + powShift) / ((k + factShift).factorial : ℝ)) * (A ^ k) a b =
      (((pnum0 : ℝ) * (mulNum : ℝ) ^ k) /
        ((((factShift.factorial : Int) : ℝ) *
            ∏ j ∈ Finset.range k, ((factShift + 1 + j : ℕ) : ℝ)) *
          ((pden0 : ℝ) * (mulDen : ℝ) ^ k))) * (A_z.toMatrix ^ k) a b := by
    rw [hAk, factorial_add_eq_prod]
    have hmul_pow : (mulNum : ℝ) ^ k / (mulDen : ℝ) ^ k = δ ^ k * c_A ^ k := by
      rw [← div_pow, ← hδc, mul_pow]
    have hden_ne : (pden0 : ℝ) ≠ 0 := by positivity
    have hmd_ne : (mulDen : ℝ) ^ k ≠ 0 := by positivity
    have hf_ne : (factShift.factorial : ℝ) *
        ∏ j ∈ Finset.range k, ((factShift + 1 + j : ℕ) : ℝ) ≠ 0 := by positivity
    calc (δ ^ (k + powShift) /
          ((factShift.factorial : ℝ) * ∏ j ∈ Finset.range k, ((factShift + 1 + j : ℕ) : ℝ))) *
          (c_A ^ k * (A_z.toMatrix ^ k) a b)
      _ = (δ ^ powShift * (δ ^ k * c_A ^ k) /
            ((factShift.factorial : ℝ) * ∏ j ∈ Finset.range k, ((factShift + 1 + j : ℕ) : ℝ))) *
            (A_z.toMatrix ^ k) a b := by rw [pow_add]; ring
      _ = (((pnum0 : ℝ) / (pden0 : ℝ)) * ((mulNum : ℝ) ^ k / (mulDen : ℝ) ^ k) /
            ((factShift.factorial : ℝ) * ∏ j ∈ Finset.range k, ((factShift + 1 + j : ℕ) : ℝ))) *
            (A_z.toMatrix ^ k) a b := by rw [h0, hmul_pow]
      _ = (((pnum0 : ℝ) * (mulNum : ℝ) ^ k) /
            ((((factShift.factorial : Int) : ℝ) *
                ∏ j ∈ Finset.range k, ((factShift + 1 + j : ℕ) : ℝ)) *
              ((pden0 : ℝ) * (mulDen : ℝ) ^ k))) * (A_z.toMatrix ^ k) a b := by
          simp only [Int.cast_natCast]
          field_simp
  rw [hterm_eq, ← sub_mul, abs_mul]
  have hle_ab : |(A_z.toMatrix ^ k) a b| ≤ M_Az ^ k := hpowZ k a b
  calc |_ - _| * |(A_z.toMatrix ^ k) a b|
    _ ≤ (S : ℝ)⁻¹ * |(A_z.toMatrix ^ k) a b| := by
        exact mul_le_mul_of_nonneg_right (by simpa using hcoeff) (abs_nonneg _)
    _ ≤ (S : ℝ)⁻¹ * M_Az ^ k :=
        mul_le_mul_of_nonneg_left hle_ab (by positivity)

end Papers.arxiv_2512_02579
