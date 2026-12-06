module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13554.MomentEstimates

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hawkes iVi Scheme: Uniform `L¹` and `L²` Moment Bounds

This module proves the uniform `L¹` and `L²` moment bounds for `(Λ^n, Z^n, N^n)` across all
discretization steps `n` (including finitely many small steps before `k_0^n < 1`) and all
probability space realizations `S : HawkesIviScheme P T g₀ K n`.

## Main declarations

* `Papers.«arxiv-2511.13554».exists_uniform_bound_schemeLambda_sq`,
  `Papers.«arxiv-2511.13554».exists_uniform_bound_schemeLambda`,
  `Papers.«arxiv-2511.13554».bddAbove_range_integral_sup_schemeLambda_sq`,
  `Papers.«arxiv-2511.13554».bddAbove_range_integral_sup_schemeLambda`
* `Papers.«arxiv-2511.13554».exists_uniform_bound_schemeZ_sq`,
  `Papers.«arxiv-2511.13554».bddAbove_range_integral_sup_schemeZ_sq`
* `Papers.«arxiv-2511.13554».exists_uniform_bound_schemeCount_sq`,
  `Papers.«arxiv-2511.13554».exists_uniform_bound_schemeCount`,
  `Papers.«arxiv-2511.13554».bddAbove_range_integral_sup_schemeCount_sq`,
  `Papers.«arxiv-2511.13554».bddAbove_range_integral_sup_schemeCount`

## Source correspondence

* Lemma 5.4 (Equation (5.6),
  Equation (5.7)):
  `exists_uniform_bound_schemeLambda`, `exists_uniform_bound_schemeLambda_sq`,
  `bddAbove_range_integral_sup_schemeLambda`, `bddAbove_range_integral_sup_schemeLambda_sq`.
* Remark 5.5 (Equation (5.9)):
  `exists_uniform_bound_schemeZ_sq`, `bddAbove_range_integral_sup_schemeZ_sq`,
  `exists_uniform_bound_schemeCount_sq`, `exists_uniform_bound_schemeCount`,
  `bddAbove_range_integral_sup_schemeCount_sq`, `bddAbove_range_integral_sup_schemeCount`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2511_13554

section UniformBounds

private def recSumBound (B₀ B₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => B₀ + (1 + B₁) * recSumBound B₀ B₁ i

private lemma recSumBound_nonneg {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) :
    ∀ i : ℕ, 0 ≤ recSumBound B₀ B₁ i
  | 0 => le_rfl
  | i + 1 => add_nonneg hB₀ (mul_nonneg (by linarith) (recSumBound_nonneg hB₀ hB₁ i))

private def finiteStepLambdaSqBound (g₀ K : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ kernelWeight K T n 0 < 1 then
    let k0 := kernelWeight K T n 0
    let GT := ∫ s in (0 : ℝ)..T, g₀ s
    let KT := ∫ s in (0 : ℝ)..T, K s
    let A := 2 / (1 - k0) ^ 3 + 2 / (1 - k0) ^ 2
    let B₀ := 2 / (1 - k0) ^ 3 + A * (2 * GT ^ 2)
    let B₁ := A * (2 * KT ^ 2 * (n : ℝ))
    2 * GT ^ 2 + 2 * KT ^ 2 * (n : ℝ) * recSumBound B₀ B₁ n
  else 0

private lemma finiteStepLambdaSqBound_nonneg (g₀ K : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    0 ≤ finiteStepLambdaSqBound g₀ K T n := by
  unfold finiteStepLambdaSqBound
  split_ifs with h
  · have h1k : 0 < 1 - kernelWeight K T n 0 := sub_pos.mpr h.2
    have hA : 0 ≤ 2 / (1 - kernelWeight K T n 0) ^ 3 + 2 / (1 - kernelWeight K T n 0) ^ 2 := by
      positivity
    have hB0 : 0 ≤ 2 / (1 - kernelWeight K T n 0) ^ 3 +
        (2 / (1 - kernelWeight K T n 0) ^ 3 + 2 / (1 - kernelWeight K T n 0) ^ 2) *
          (2 * (∫ s in (0 : ℝ)..T, g₀ s) ^ 2) := by positivity
    have hB1 : 0 ≤ (2 / (1 - kernelWeight K T n 0) ^ 3 + 2 / (1 - kernelWeight K T n 0) ^ 2) *
        (2 * (∫ s in (0 : ℝ)..T, K s) ^ 2 * (n : ℝ)) := by positivity
    have hrec := recSumBound_nonneg hB0 hB1 n
    positivity
  · exact le_rfl

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 :=
  sq_sum_le_card_mul_sum_sq

private lemma volterra_grid_sum_eq_endpoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ}
    (S : HawkesIviScheme P T g₀ K n) {k : ℕ} (hk : k ≤ n) (ω : Ω) :
    ∫ s in Icc 0 (gridPt T n k),
        S.schemeCount (gridPt T n k - s) ω ∂(discreteKernelMeasure K T n) =
      ∑ l ∈ Finset.range k, kernelWeight K T n l * S.schemeCount (gridPt T n (k - l)) ω := by
  rw [setIntegral_Icc_discreteKernelMeasure S.hT.le S.hK_nonneg S.hn]
  have hfilt : (Finset.range n).filter (fun l ↦ gridPt T n l ≤ gridPt T n k) =
      Finset.range (min n (k + 1)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff,
      gridPt_le_iff_le_floor S.hT S.hn (gridPt_nonneg S.hT.le n k),
      floor_mul_gridPt_div S.hT S.hn k]
    omega
  rw [hfilt]
  have hterm : ∀ l < k,
      kernelWeight K T n l * S.schemeCount (gridPt T n k - gridPt T n l) ω =
        kernelWeight K T n l * S.schemeCount (gridPt T n (k - l)) ω := fun l hl ↦ by
    rw [gridPt_sub_gridPt T n l k hl.le]
  rcases lt_or_eq_of_le hk with hk_lt | rfl
  · rw [min_eq_right hk_lt, Finset.sum_range_succ, sub_self, S.schemeCount_zero, mul_zero,
      add_zero]
    exact Finset.sum_congr rfl fun l hl ↦ hterm l (Finset.mem_range.mp hl)
  · rw [min_eq_left (Nat.le_succ k)]
    exact Finset.sum_congr rfl fun l hl ↦ hterm l (Finset.mem_range.mp hl)

private lemma integral_schemeLambda_T_sq_le_finiteStepBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ} (S : HawkesIviScheme P T g₀ K n) :
    ∫ ω, (S.schemeLambda T ω) ^ 2 ∂P ≤ finiteStepLambdaSqBound g₀ K T n := by
  let k0 := kernelWeight K T n 0
  let GT := ∫ s in (0 : ℝ)..T, g₀ s
  let KT := ∫ s in (0 : ℝ)..T, K s
  have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp S.hn
  have h1k_pos : 0 < 1 - k0 := sub_pos.mpr S.hk0
  have hk0_nonneg : 0 ≤ k0 := kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn S.hn
  have hGT_eq_sum : GT = ∑ j ∈ Finset.range n, g0Weight g₀ T n j := by
    have heq := (sum_g0Weight_eq_integral S.hT.le S.hg₀_int S.hn le_rfl).symm
    rwa [gridPt_self T hn_ne] at heq
  have hKT_eq_sum : KT = ∑ j ∈ Finset.range n, kernelWeight K T n j := by
    have heq := (sum_kernelWeight_eq_integral S.hT.le S.hK_int S.hn le_rfl).symm
    rwa [gridPt_self T hn_ne] at heq
  have hg0_le_GT : ∀ i < n, g0Weight g₀ T n i ≤ GT := fun i hi ↦ by
    rw [hGT_eq_sum]
    exact Finset.single_le_sum
      (fun j hj ↦ g0Weight_nonneg S.hT.le S.hg₀_nonneg S.hn (Finset.mem_range.mp hj))
      (Finset.mem_range.mpr hi)
  have hk_le_KT : ∀ j < n, kernelWeight K T n j ≤ KT := fun j hj ↦ by
    rw [hKT_eq_sum]
    exact Finset.single_le_sum
      (fun l hl ↦ kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn (Finset.mem_range.mp hl))
      (Finset.mem_range.mpr hj)
  let A := 2 / (1 - k0) ^ 3 + 2 / (1 - k0) ^ 2
  let B₀ := 2 / (1 - k0) ^ 3 + A * (2 * GT ^ 2)
  let B₁ := A * (2 * KT ^ 2 * (n : ℝ))
  have hA_nonneg : 0 ≤ A := by positivity
  have h_sum_Nhat : ∀ i ≤ n,
      ∑ j ∈ Finset.range i, ∫ ω, (S.Nhat j ω : ℝ) ^ 2 ∂P ≤ recSumBound B₀ B₁ i := by
    intro i hi
    induction i with
    | zero => simp [recSumBound]
    | succ i ih =>
      have hi_lt : i < n := Nat.lt_of_succ_le hi
      have hα_int := (S.memLp_alpha hi_lt).integrable one_le_two
      have hN_int := (S.memLp_Nhat hi_lt).integrable one_le_two
      have hEN_eq_Elam : ∫ ω, (S.Nhat i ω : ℝ) ∂P = ∫ ω, S.lamHat i ω ∂P := by
        rw [← integral_condExp (S.filtration.le (gridPt T n i)),
          integral_congr_ae (S.condExp_Nhat_eq le_rfl hi_lt),
          integral_condExp (S.filtration.le (gridPt T n i))]
      have hElam_expand : ∫ ω, S.lamHat i ω ∂P =
          (∫ ω, S.alpha i ω ∂P) + k0 * ∫ ω, (S.Nhat i ω : ℝ) ∂P := by
        have hfun : S.lamHat i = fun ω ↦ S.alpha i ω + k0 * (S.Nhat i ω : ℝ) := by
          ext ω; exact S.lamHat_def i ω
        rw [hfun, integral_add hα_int (hN_int.const_mul k0), integral_const_mul]
      have hEN_eq : ∫ ω, (S.Nhat i ω : ℝ) ∂P = (∫ ω, S.alpha i ω ∂P) / (1 - k0) := by
        have h1 : (∫ ω, (S.Nhat i ω : ℝ) ∂P) * (1 - k0) = ∫ ω, S.alpha i ω ∂P := by
          linarith [hEN_eq_Elam, hElam_expand]
        exact (eq_div_iff h1k_pos.ne').mpr h1
      have hEZ2_eq : ∫ ω, ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 ∂P =
          (k0 ^ 2 + (1 - k0) ^ 2) * ∫ ω, S.lamHat i ω ∂P := by
        rw [← integral_condExp (S.filtration.le (gridPt T n i)),
          integral_congr_ae (S.condExp_Zhat_sq_eq le_rfl hi_lt),
          integral_const_mul, integral_condExp (S.filtration.le (gridPt T n i))]
      have hc_le_one : k0 ^ 2 + (1 - k0) ^ 2 ≤ 1 := by nlinarith [S.hk0, hk0_nonneg]
      have hEα_nonneg : 0 ≤ ∫ ω, S.alpha i ω ∂P :=
        integral_nonneg fun ω ↦ S.alpha_nonneg hi_lt ω
      have hEZ2_le : ∫ ω, ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 ∂P ≤
          (∫ ω, S.alpha i ω ∂P) / (1 - k0) := by
        rw [hEZ2_eq, ← hEN_eq_Elam, hEN_eq]
        exact mul_le_of_le_one_left (div_nonneg hEα_nonneg h1k_pos.le) hc_le_one
      have hN_pw : ∀ ω, (1 - k0) ^ 2 * (S.Nhat i ω : ℝ) ^ 2 ≤
          2 * ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 + 2 * (S.alpha i ω) ^ 2 := fun ω ↦ by
        have h_id : (1 - k0) * (S.Nhat i ω : ℝ) =
            ((S.Nhat i ω : ℝ) - S.lamHat i ω) + S.alpha i ω := by
          rw [S.lamHat_def]; ring
        have hsq : ((1 - k0) * (S.Nhat i ω : ℝ)) ^ 2 ≤
            2 * ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 + 2 * (S.alpha i ω) ^ 2 := by
          rw [h_id]; nlinarith [sq_nonneg (((S.Nhat i ω : ℝ) - S.lamHat i ω) - S.alpha i ω)]
        linarith [show ((1 - k0) * (S.Nhat i ω : ℝ)) ^ 2 = (1 - k0) ^ 2 * (S.Nhat i ω : ℝ) ^ 2
          by ring]
      have hZ_sq_int : Integrable (fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2) P :=
        ((S.memLp_Nhat hi_lt).sub (S.memLp_lamHat hi_lt)).integrable_sq
      have hα_sq_int : Integrable (fun ω ↦ (S.alpha i ω) ^ 2) P :=
        (S.memLp_alpha hi_lt).integrable_sq
      have hEN2_raw : (1 - k0) ^ 2 * ∫ ω, (S.Nhat i ω : ℝ) ^ 2 ∂P ≤
          2 * ∫ ω, ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 ∂P + 2 * ∫ ω, (S.alpha i ω) ^ 2 ∂P := by
        have hm := integral_mono ((S.memLp_Nhat hi_lt).integrable_sq.const_mul ((1 - k0) ^ 2))
          ((hZ_sq_int.const_mul 2).add (hα_sq_int.const_mul 2)) hN_pw
        change (∫ ω, (1 - k0) ^ 2 * (S.Nhat i ω : ℝ) ^ 2 ∂P) ≤
          ∫ ω, 2 * ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 + 2 * (S.alpha i ω) ^ 2 ∂P at hm
        rw [integral_add (hZ_sq_int.const_mul 2) (hα_sq_int.const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul] at hm
        exact hm
      have hEα_le_sq : ∫ ω, S.alpha i ω ∂P ≤ 1 + ∫ ω, (S.alpha i ω) ^ 2 ∂P := by
        have hm := integral_mono hα_int ((integrable_const (1 : ℝ)).add hα_sq_int) fun ω ↦
          show S.alpha i ω ≤ 1 + (S.alpha i ω) ^ 2 by nlinarith [sq_nonneg (S.alpha i ω - 1 / 2)]
        change (∫ ω, S.alpha i ω ∂P) ≤ ∫ ω, (1 : ℝ) + (S.alpha i ω) ^ 2 ∂P at hm
        rw [integral_add (integrable_const (1 : ℝ)) hα_sq_int, integral_const, probReal_univ,
          one_smul] at hm
        exact hm
      have hEN2_le_α : ∫ ω, (S.Nhat i ω : ℝ) ^ 2 ∂P ≤
          2 / (1 - k0) ^ 3 + A * ∫ ω, (S.alpha i ω) ^ 2 ∂P := by
        rw [← le_div_iff₀' (sq_pos_of_pos h1k_pos)] at hEN2_raw
        have hstep1 : (2 * ∫ ω, ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 ∂P +
            2 * ∫ ω, (S.alpha i ω) ^ 2 ∂P) / (1 - k0) ^ 2 ≤
            2 / (1 - k0) ^ 3 * (∫ ω, S.alpha i ω ∂P) +
              2 / (1 - k0) ^ 2 * ∫ ω, (S.alpha i ω) ^ 2 ∂P := by
          have h1 : (2 * ∫ ω, ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 ∂P +
              2 * ∫ ω, (S.alpha i ω) ^ 2 ∂P) / (1 - k0) ^ 2 ≤
              (2 * ((∫ ω, S.alpha i ω ∂P) / (1 - k0)) +
                2 * ∫ ω, (S.alpha i ω) ^ 2 ∂P) / (1 - k0) ^ 2 := by gcongr
          refine h1.trans_eq ?_; field_simp [h1k_pos.ne']
        have hstep2 : 2 / (1 - k0) ^ 3 * (∫ ω, S.alpha i ω ∂P) +
              2 / (1 - k0) ^ 2 * ∫ ω, (S.alpha i ω) ^ 2 ∂P ≤
            2 / (1 - k0) ^ 3 + A * ∫ ω, (S.alpha i ω) ^ 2 ∂P := by
          have hpos3 : 0 ≤ 2 / (1 - k0) ^ 3 := by positivity
          calc 2 / (1 - k0) ^ 3 * (∫ ω, S.alpha i ω ∂P) +
                2 / (1 - k0) ^ 2 * ∫ ω, (S.alpha i ω) ^ 2 ∂P
              ≤ 2 / (1 - k0) ^ 3 * (1 + ∫ ω, (S.alpha i ω) ^ 2 ∂P) +
                  2 / (1 - k0) ^ 2 * ∫ ω, (S.alpha i ω) ^ 2 ∂P := by gcongr
            _ = 2 / (1 - k0) ^ 3 + A * ∫ ω, (S.alpha i ω) ^ 2 ∂P := by dsimp only [A]; ring
        exact hEN2_raw.trans (hstep1.trans hstep2)
      have hα_sq_pw : ∀ ω, (S.alpha i ω) ^ 2 ≤
          2 * GT ^ 2 + 2 * KT ^ 2 * (n : ℝ) * ∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ) ^ 2 := by
        intro ω
        have hα_le : S.alpha i ω ≤ GT + KT * ∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ) := by
          rw [S.alpha_def, Finset.mul_sum]
          refine add_le_add (hg0_le_GT i hi_lt) (Finset.sum_le_sum fun j hj ↦ ?_)
          exact mul_le_mul_of_nonneg_right (hk_le_KT (i - j) ((Nat.sub_le i j).trans_lt hi_lt))
            (Nat.cast_nonneg _)
        have hα_nn : 0 ≤ S.alpha i ω := S.alpha_nonneg hi_lt ω
        have hcs : (∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ)) ^ 2 ≤
            (n : ℝ) * ∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ) ^ 2 := by
          calc (∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ)) ^ 2
              ≤ ((Finset.range i).card : ℝ) * ∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ) ^ 2 :=
                sq_sum_le_card_mul_sum_sq_real (Finset.range i) (fun j ↦ (S.Nhat j ω : ℝ))
            _ ≤ (n : ℝ) * ∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ) ^ 2 := by
                rw [Finset.card_range]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi_lt.le)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hsq1 : (S.alpha i ω) ^ 2 ≤
            (GT + KT * ∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ)) ^ 2 := by nlinarith
        have hsq2 : (GT + KT * ∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ)) ^ 2 ≤
            2 * GT ^ 2 + 2 * KT ^ 2 * (∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ)) ^ 2 := by
          nlinarith [sq_nonneg (GT - KT * ∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ))]
        nlinarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * KT ^ 2 by positivity)]
      have hsum_int : Integrable (∑ j ∈ Finset.range i, fun ω ↦ (S.Nhat j ω : ℝ) ^ 2) P :=
        integrable_finsetSum' _ fun j hj ↦
          (S.memLp_Nhat ((Finset.mem_range.mp hj).trans hi_lt)).integrable_sq
      have hEα_sq_le : ∫ ω, (S.alpha i ω) ^ 2 ∂P ≤
          2 * GT ^ 2 + 2 * KT ^ 2 * (n : ℝ) *
            ∑ j ∈ Finset.range i, ∫ ω, (S.Nhat j ω : ℝ) ^ 2 ∂P := by
        have hm := integral_mono hα_sq_int
          ((integrable_const (2 * GT ^ 2)).add (hsum_int.const_mul (2 * KT ^ 2 * (n : ℝ))))
          fun ω ↦ by simpa [Finset.sum_apply] using hα_sq_pw ω
        change (∫ ω, (S.alpha i ω) ^ 2 ∂P) ≤
          ∫ ω, 2 * GT ^ 2 + 2 * KT ^ 2 * (n : ℝ) *
            (∑ j ∈ Finset.range i, fun ω'' ↦ (S.Nhat j ω'' : ℝ) ^ 2) ω ∂P at hm
        rw [integral_add (integrable_const _) (hsum_int.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul] at hm
        have hsum_eq := integral_finsetSum (Finset.range i) fun j hj ↦
          (S.memLp_Nhat ((Finset.mem_range.mp hj).trans hi_lt)).integrable_sq
        simp_rw [Finset.sum_apply] at hm
        rw [hsum_eq] at hm
        exact hm
      rw [Finset.sum_range_succ, recSumBound]
      have hih := ih hi_lt.le
      calc (∑ j ∈ Finset.range i, ∫ ω, (S.Nhat j ω : ℝ) ^ 2 ∂P) + ∫ ω, (S.Nhat i ω : ℝ) ^ 2 ∂P
          ≤ (∑ j ∈ Finset.range i, ∫ ω, (S.Nhat j ω : ℝ) ^ 2 ∂P) +
              (2 / (1 - k0) ^ 3 + A * (2 * GT ^ 2 + 2 * KT ^ 2 * (n : ℝ) *
                ∑ j ∈ Finset.range i, ∫ ω, (S.Nhat j ω : ℝ) ^ 2 ∂P)) := by
            linarith [mul_le_mul_of_nonneg_left hEα_sq_le hA_nonneg]
        _ = B₀ + (1 + B₁) * ∑ j ∈ Finset.range i, ∫ ω, (S.Nhat j ω : ℝ) ^ 2 ∂P := by
            dsimp only [B₀, B₁]; ring
        _ ≤ B₀ + (1 + B₁) * recSumBound B₀ B₁ i := by gcongr
  have hLam_pw : ∀ ω, (S.schemeLambda T ω) ^ 2 ≤
      2 * GT ^ 2 + 2 * KT ^ 2 * (n : ℝ) * ∑ j ∈ Finset.range n, (S.Nhat j ω : ℝ) ^ 2 := by
    intro ω
    have hvol := S.schemeLambda_eq_volterra S.hT.le le_rfl ω
    have hfloor_T : ⌊(n : ℝ) * T / T⌋₊ = n := by
      rw [mul_div_cancel_right₀ _ S.hT.ne', Nat.floor_natCast]
    rw [hfloor_T, gridPt_self T hn_ne,
      setIntegral_Icc_discreteKernelMeasure S.hT.le S.hK_nonneg S.hn] at hvol
    have hcnt_le : ∀ m ∈ (Finset.range n).filter (fun m ↦ gridPt T n m ≤ T),
        kernelWeight K T n m * S.schemeCount (T - gridPt T n m) ω ≤
          kernelWeight K T n m * S.schemeCount T ω := fun m hm ↦
      mul_le_mul_of_nonneg_left
        (S.monotone_schemeCount ω (sub_le_self T (gridPt_nonneg S.hT.le n m)))
        (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn
          (Finset.mem_range.mp (Finset.mem_filter.mp hm).1))
    have hsum_k_le : ∑ m ∈ (Finset.range n).filter (fun m ↦ gridPt T n m ≤ T),
        kernelWeight K T n m ≤ KT := by
      rw [hKT_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ ↦
        kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn (Finset.mem_range.mp hm)
    have hLam_le : S.schemeLambda T ω ≤ GT + KT * ∑ j ∈ Finset.range n, (S.Nhat j ω : ℝ) := by
      have hNT : S.schemeCount T ω = ∑ j ∈ Finset.range n, (S.Nhat j ω : ℝ) := by
        rw [HawkesIviScheme.schemeCount_def, hfloor_T]
      rw [hvol, ← hNT]
      refine add_le_add le_rfl ?_
      calc ∑ m ∈ (Finset.range n).filter (fun m ↦ gridPt T n m ≤ T),
              kernelWeight K T n m * S.schemeCount (T - gridPt T n m) ω
          ≤ (∑ m ∈ (Finset.range n).filter (fun m ↦ gridPt T n m ≤ T),
              kernelWeight K T n m) * S.schemeCount T ω := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hcnt_le
        _ ≤ KT * S.schemeCount T ω :=
            mul_le_mul_of_nonneg_right hsum_k_le (S.schemeCount_nonneg T ω)
    have hcs : (∑ j ∈ Finset.range n, (S.Nhat j ω : ℝ)) ^ 2 ≤
        (n : ℝ) * ∑ j ∈ Finset.range n, (S.Nhat j ω : ℝ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq_real (Finset.range n) (fun j ↦ (S.Nhat j ω : ℝ))
    have hLam_nn : 0 ≤ S.schemeLambda T ω := S.schemeLambda_nonneg le_rfl ω
    have hsq1 : (S.schemeLambda T ω) ^ 2 ≤
        (GT + KT * ∑ j ∈ Finset.range n, (S.Nhat j ω : ℝ)) ^ 2 := by nlinarith
    have hsq2 : (GT + KT * ∑ j ∈ Finset.range n, (S.Nhat j ω : ℝ)) ^ 2 ≤
        2 * GT ^ 2 + 2 * KT ^ 2 * (∑ j ∈ Finset.range n, (S.Nhat j ω : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (GT - KT * ∑ j ∈ Finset.range n, (S.Nhat j ω : ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * KT ^ 2 by positivity)]
  have hsum_int : Integrable (∑ j ∈ Finset.range n, fun ω ↦ (S.Nhat j ω : ℝ) ^ 2) P :=
    integrable_finsetSum' _ fun j hj ↦ (S.memLp_Nhat (Finset.mem_range.mp hj)).integrable_sq
  have hm := integral_mono (S.memLp_schemeLambda le_rfl).integrable_sq
    ((integrable_const (2 * GT ^ 2)).add (hsum_int.const_mul (2 * KT ^ 2 * (n : ℝ))))
    fun ω ↦ by simpa [Finset.sum_apply] using hLam_pw ω
  change (∫ ω, (S.schemeLambda T ω) ^ 2 ∂P) ≤
    ∫ ω, 2 * GT ^ 2 + 2 * KT ^ 2 * (n : ℝ) *
      (∑ j ∈ Finset.range n, fun ω'' ↦ (S.Nhat j ω'' : ℝ) ^ 2) ω ∂P at hm
  rw [integral_add (integrable_const _) (hsum_int.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hm
  have hsum_eq := integral_finsetSum (Finset.range n) fun j hj ↦
    (S.memLp_Nhat (Finset.mem_range.mp hj)).integrable_sq
  simp_rw [Finset.sum_apply] at hm
  rw [hsum_eq] at hm
  have hcond : 1 ≤ n ∧ kernelWeight K T n 0 < 1 := ⟨S.hn, S.hk0⟩
  unfold finiteStepLambdaSqBound
  split_ifs
  dsimp only
  refine hm.trans ?_
  gcongr
  exact h_sum_Nhat n le_rfl

private lemma exists_theta_n1_volterra {T : ℝ} (hT : 0 < T)
    {K : ℝ → ℝ} (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {C : ℝ} (hC : 0 < C) :
    ∃ (θ : ℝ) (n₁ : ℕ), 0 < θ ∧ 1 ≤ n₁ ∧
      ∀ n ≥ n₁, C * (∑ i ∈ Finset.range n,
        Real.exp (-θ * gridPt T n i) * kernelWeight K T n i) ≤ 3 / 4 := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let F : ℕ → ℝ → ℝ := fun m s ↦ Real.exp (-(m : ℝ) * s) * K s
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) μ := fun m ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
      hK_int.aestronglyMeasurable
  have hF_bound : ∀ m : ℕ, ∀ᵐ s ∂μ, ‖F m s‖ ≤ ‖K s‖ := fun m ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    dsimp only [F]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hs.1, Nat.cast_nonneg (α := ℝ) m]))
  have hae_ne_zero : ∀ᵐ s ∂μ, s ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
  have hF_lim : ∀ᵐ s ∂μ, Tendsto (fun m : ℕ ↦ F m s) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne_zero] with s hs hs0
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ) * s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * s) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hs_pos
      have h_atBot : Tendsto (fun m : ℕ ↦ -(m : ℝ) * s) atTop atBot := by
        have hfn : (fun m : ℕ ↦ -(m : ℝ) * s) = Neg.neg ∘ fun m : ℕ ↦ (m : ℝ) * s := by
          ext m; simp [neg_mul]
        rw [hfn]
        exact tendsto_neg_atTop_atBot.comp h1
      exact Real.tendsto_exp_atBot.comp h_atBot
    simpa [F, zero_mul] using hexp0.mul_const (K s)
  have h_dct :=
    tendsto_integral_of_dominated_convergence (fun s ↦ ‖K s‖) hF_meas hK_int.norm hF_bound hF_lim
  simp only [integral_zero] at h_dct
  have hhalf_pos : 0 < 1 / (2 * C) := by positivity
  obtain ⟨m₀, hm₀⟩ :=
    eventually_atTop.mp (h_dct.eventually (Iio_mem_nhds hhalf_pos))
  let m := m₀ + 1
  let θ : ℝ := (m : ℝ)
  have hθ_pos : 0 < θ := by dsimp only [θ, m]; positivity
  have hint_lt : ∫ s in Icc 0 T, Real.exp (-θ * s) * K s < 1 / (2 * C) :=
    hm₀ m (Nat.le_add_right m₀ 1)
  have hexp_tendsto : Tendsto (fun n : ℕ ↦ Real.exp (θ * T / (n : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ θ * T / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomp : (fun n : ℕ ↦ Real.exp (θ * T / (n : ℝ))) =
        Real.exp ∘ fun n : ℕ ↦ θ * T / (n : ℝ) := rfl
    rw [hcomp, ← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp h0
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (hexp_tendsto.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)))
  refine ⟨θ, max N₁ 1, hθ_pos, le_max_right N₁ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
  have hn_pos : 0 < n := hn1
  have hexp_lt : Real.exp (θ * T / (n : ℝ)) < 3 / 2 :=
    hN₁ n ((le_max_left N₁ 1).trans hn)
  have h_adj_int : ∀ i < n,
      IntervalIntegrable (fun s ↦ Real.exp (θ * T / (n : ℝ)) * (Real.exp (-θ * s) * K s))
        volume (gridPt T n i) (gridPt T n (i + 1)) := by
    intro i hi
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_mono hT.le n (Nat.le_succ i))]
    have hsub : Icc (gridPt T n i) (gridPt T n (i + 1)) ⊆ Icc 0 T := fun s hs ↦
      ⟨(gridPt_nonneg hT.le n i).trans hs.1, hs.2.trans (gridPt_le_T hT.le hn_pos hi)⟩
    have hcont : ContinuousOn (fun s ↦ Real.exp (θ * T / (n : ℝ)) * Real.exp (-θ * s))
        (Icc (gridPt T n i) (gridPt T n (i + 1))) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
    have hmul : (fun s ↦ Real.exp (θ * T / (n : ℝ)) * (Real.exp (-θ * s) * K s)) =
        fun s ↦ (Real.exp (θ * T / (n : ℝ)) * Real.exp (-θ * s)) * K s := by ext s; ring
    rw [hmul]
    exact (hK_int.mono_set hsub).continuousOn_mul hcont isCompact_Icc
  have hterm_le : ∀ i ∈ Finset.range n,
      Real.exp (-θ * gridPt T n i) * kernelWeight K T n i ≤
        ∫ s in gridPt T n i..gridPt T n (i + 1),
          Real.exp (θ * T / (n : ℝ)) * (Real.exp (-θ * s) * K s) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [kernelWeight_def, ← intervalIntegral.integral_const_mul]
    have hKi : IntervalIntegrable (fun s ↦ Real.exp (-θ * gridPt T n i) * K s)
        volume (gridPt T n i) (gridPt T n (i + 1)) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_mono hT.le n (Nat.le_succ i))]
      exact (hK_int.mono_set fun s (hs : s ∈ Icc _ _) ↦
        ⟨(gridPt_nonneg hT.le n i).trans hs.1,
          hs.2.trans (gridPt_le_T hT.le hn_pos hi_lt)⟩).const_mul _
    refine intervalIntegral.integral_mono_on (gridPt_mono hT.le n (Nat.le_succ i))
      hKi (h_adj_int i hi_lt) fun s (hs : s ∈ Icc (gridPt T n i) (gridPt T n (i + 1))) ↦ ?_
    have hs_T : s ∈ Icc 0 T :=
      ⟨(gridPt_nonneg hT.le n i).trans hs.1, hs.2.trans (gridPt_le_T hT.le hn_pos hi_lt)⟩
    have hstep_gap : s - gridPt T n i ≤ T / (n : ℝ) := by
      have h1 : gridPt T n (i + 1) - gridPt T n i = T / (n : ℝ) := by
        simp only [gridPt_def, Nat.cast_add, Nat.cast_one]; ring
      linarith [hs.2]
    have hexp_ineq : Real.exp (-θ * gridPt T n i) ≤
        Real.exp (θ * T / (n : ℝ)) * Real.exp (-θ * s) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul_gap : θ * (s - gridPt T n i) ≤ θ * (T / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep_gap hθ_pos.le
      have h_id1 : θ * (s - gridPt T n i) = θ * s - θ * gridPt T n i := by ring
      have h_id2 : θ * (T / (n : ℝ)) = θ * T / (n : ℝ) := by ring
      linarith
    calc Real.exp (-θ * gridPt T n i) * K s
        ≤ (Real.exp (θ * T / (n : ℝ)) * Real.exp (-θ * s)) * K s :=
          mul_le_mul_of_nonneg_right hexp_ineq (hK_nonneg s hs_T)
      _ = Real.exp (θ * T / (n : ℝ)) * (Real.exp (-θ * s) * K s) := mul_assoc _ _ _
  have hsum_le : ∑ i ∈ Finset.range n, Real.exp (-θ * gridPt T n i) * kernelWeight K T n i ≤
      Real.exp (θ * T / (n : ℝ)) * ∫ s in Icc 0 T, Real.exp (-θ * s) * K s := by
    calc ∑ i ∈ Finset.range n, Real.exp (-θ * gridPt T n i) * kernelWeight K T n i
        ≤ ∑ i ∈ Finset.range n, ∫ s in gridPt T n i..gridPt T n (i + 1),
            Real.exp (θ * T / (n : ℝ)) * (Real.exp (-θ * s) * K s) := Finset.sum_le_sum hterm_le
      _ = ∫ s in (0 : ℝ)..T, Real.exp (θ * T / (n : ℝ)) * (Real.exp (-θ * s) * K s) := by
          have hsum := intervalIntegral.sum_integral_adjacent_intervals h_adj_int
          simp only [gridPt_zero, gridPt_self T hn_pos.ne'] at hsum
          exact hsum
      _ = Real.exp (θ * T / (n : ℝ)) * ∫ s in Icc 0 T, Real.exp (-θ * s) * K s := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT.le,
            MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hint_nonneg : 0 ≤ ∫ s in Icc 0 T, Real.exp (-θ * s) * K s :=
    setIntegral_nonneg measurableSet_Icc fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (hK_nonneg s hs)
  have hC_int : C * ∫ s in Icc 0 T, Real.exp (-θ * s) * K s ≤ 1 / 2 := by
    have h1 := mul_lt_mul_of_pos_left hint_lt hC
    have h2 : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hC.ne']
    linarith
  calc C * ∑ i ∈ Finset.range n, Real.exp (-θ * gridPt T n i) * kernelWeight K T n i
      ≤ C * (Real.exp (θ * T / (n : ℝ)) * ∫ s in Icc 0 T, Real.exp (-θ * s) * K s) :=
        mul_le_mul_of_nonneg_left hsum_le hC.le
    _ = Real.exp (θ * T / (n : ℝ)) * (C * ∫ s in Icc 0 T, Real.exp (-θ * s) * K s) := by ring
    _ ≤ (3 / 2) * (1 / 2) :=
        mul_le_mul hexp_lt.le hC_int (mul_nonneg hC.le hint_nonneg) (by norm_num)
    _ = 3 / 4 := by norm_num

private lemma integral_schemeLambda_T_sq_le_volterra
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ} (S : HawkesIviScheme P T g₀ K n)
    {C θ : ℝ} (hC_def : C = 2 * (∫ s in (0 : ℝ)..T, g₀ s) ^ 2 +
      4 * (∫ s in (0 : ℝ)..T, K s) ^ 2 + 8 * (∫ s in (0 : ℝ)..T, K s) + 1)
    (hθ_pos : 0 < θ)
    (h_small : C * (∑ m ∈ Finset.range n,
      Real.exp (-θ * gridPt T n m) * kernelWeight K T n m) ≤ 3 / 4) :
    ∫ ω, (S.schemeLambda T ω) ^ 2 ∂P ≤ 4 * C * Real.exp (θ * T) := by
  let GT := ∫ s in (0 : ℝ)..T, g₀ s
  let KT := ∫ s in (0 : ℝ)..T, K s
  have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp S.hn
  have hKT_eq_sum : KT = ∑ m ∈ Finset.range n, kernelWeight K T n m := by
    have heq := (sum_kernelWeight_eq_integral S.hT.le S.hK_int S.hn le_rfl).symm
    rwa [gridPt_self T hn_ne] at heq
  have hKT_nonneg : 0 ≤ KT := by
    rw [hKT_eq_sum]
    exact Finset.sum_nonneg fun m hm ↦
      kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn (Finset.mem_range.mp hm)
  have hC_pos : 0 < C := by rw [hC_def]; positivity
  have hEN_sq_le : ∀ {u : ℝ}, 0 ≤ u → u ≤ T →
      ∫ ω, (S.schemeCount u ω) ^ 2 ∂P ≤ 2 + 4 * ∫ ω, (S.schemeLambda u ω) ^ 2 ∂P := by
    intro u hu0 huT
    have hZ_sq := (S.memLp_schemeZ huT).integrable_sq
    have hL_sq := (S.memLp_schemeLambda huT).integrable_sq
    have hL_int := (S.memLp_schemeLambda huT).integrable one_le_two
    have hpw : ∀ ω, (S.schemeCount u ω) ^ 2 ≤
        2 * (S.schemeZ u ω) ^ 2 + 2 * (S.schemeLambda u ω) ^ 2 := fun ω ↦ by
      have h_id : S.schemeCount u ω = S.schemeZ u ω + S.schemeLambda u ω := by
        rw [S.schemeZ_def]; ring
      rw [h_id]; nlinarith [sq_nonneg (S.schemeZ u ω - S.schemeLambda u ω)]
    have hm1 := integral_mono (S.memLp_schemeCount huT).integrable_sq
      ((hZ_sq.const_mul 2).add (hL_sq.const_mul 2)) hpw
    change (∫ ω, (S.schemeCount u ω) ^ 2 ∂P) ≤
      ∫ ω, 2 * (S.schemeZ u ω) ^ 2 + 2 * (S.schemeLambda u ω) ^ 2 ∂P at hm1
    rw [integral_add (hZ_sq.const_mul 2) (hL_sq.const_mul 2), integral_const_mul,
      integral_const_mul, S.integral_schemeZ_sq_eq_schemeQuadVar huT,
      S.integral_schemeQuadVar_eq hu0 huT] at hm1
    have hk0_nn : 0 ≤ kernelWeight K T n 0 := kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn S.hn
    have hc_le : kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2 ≤ 1 := by
      nlinarith [S.hk0, hk0_nn]
    have hEL_nn : 0 ≤ ∫ ω, S.schemeLambda u ω ∂P :=
      integral_nonneg fun ω ↦ S.schemeLambda_nonneg huT ω
    have hEL_le : ∫ ω, S.schemeLambda u ω ∂P ≤ 1 + ∫ ω, (S.schemeLambda u ω) ^ 2 ∂P := by
      have hm2 := integral_mono hL_int ((integrable_const (1 : ℝ)).add hL_sq) fun ω ↦
        show S.schemeLambda u ω ≤ 1 + (S.schemeLambda u ω) ^ 2 by
          nlinarith [sq_nonneg (S.schemeLambda u ω - 1 / 2)]
      change (∫ ω, S.schemeLambda u ω ∂P) ≤ ∫ ω, (1 : ℝ) + (S.schemeLambda u ω) ^ 2 ∂P at hm2
      rwa [integral_add (integrable_const _) hL_sq, integral_const, probReal_univ, one_smul] at hm2
    have hmul_le : (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
        ∫ ω, S.schemeLambda u ω ∂P ≤ 1 + ∫ ω, (S.schemeLambda u ω) ^ 2 ∂P :=
      (mul_le_of_le_one_left hEL_nn hc_le).trans hEL_le
    linarith
  have hELam_grid : ∀ i ≤ n,
      ∫ ω, (S.schemeLambda (gridPt T n i) ω) ^ 2 ∂P ≤
        C + C * ∑ l ∈ Finset.range i,
          kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P := by
    intro i hi
    have hg0_i_le : ∫ s in (0 : ℝ)..gridPt T n i, g₀ s ≤ GT := by
      have h1 := (sum_g0Weight_eq_integral S.hT.le S.hg₀_int S.hn hi).symm
      have h2 := (sum_g0Weight_eq_integral S.hT.le S.hg₀_int S.hn le_rfl).symm
      rw [gridPt_self T hn_ne] at h2
      dsimp only [GT]; rw [h1, h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun j hj _ ↦
        g0Weight_nonneg S.hT.le S.hg₀_nonneg S.hn (Finset.mem_range.mp hj)
    have hpw_grid : ∀ ω, (S.schemeLambda (gridPt T n i) ω) ^ 2 ≤
        2 * GT ^ 2 + 2 * KT * ∑ l ∈ Finset.range i,
          kernelWeight K T n l * (S.schemeCount (gridPt T n (i - l)) ω) ^ 2 := by
      intro ω
      have hvol := S.schemeLambda_eq_volterra (gridPt_nonneg S.hT.le n i)
        (gridPt_le_T S.hT.le S.hn hi) ω
      rw [floor_mul_gridPt_div S.hT S.hn i, volterra_grid_sum_eq_endpoint S hi ω] at hvol
      have hcs : (∑ l ∈ Finset.range i,
          kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω) ^ 2 ≤
          KT * ∑ l ∈ Finset.range i,
            kernelWeight K T n l * (S.schemeCount (gridPt T n (i - l)) ω) ^ 2 := by
        have hrew : ∑ l ∈ Finset.range i,
            kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω =
            ∑ l ∈ Finset.range i,
              Real.sqrt (kernelWeight K T n l) *
                (Real.sqrt (kernelWeight K T n l) * S.schemeCount (gridPt T n (i - l)) ω) :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [← mul_assoc, Real.mul_self_sqrt (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn
              ((Finset.mem_range.mp hl).trans_le hi))]
        rw [hrew]
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range i)
          (fun l ↦ Real.sqrt (kernelWeight K T n l))
          (fun l ↦ Real.sqrt (kernelWeight K T n l) * S.schemeCount (gridPt T n (i - l)) ω)
        have hsq_l : ∑ l ∈ Finset.range i, Real.sqrt (kernelWeight K T n l) ^ 2 =
            ∑ l ∈ Finset.range i, kernelWeight K T n l := Finset.sum_congr rfl fun l hl ↦
          Real.sq_sqrt (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn
            ((Finset.mem_range.mp hl).trans_le hi))
        have hsq_r : ∑ l ∈ Finset.range i,
            (Real.sqrt (kernelWeight K T n l) * S.schemeCount (gridPt T n (i - l)) ω) ^ 2 =
            ∑ l ∈ Finset.range i,
              kernelWeight K T n l * (S.schemeCount (gridPt T n (i - l)) ω) ^ 2 :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [mul_pow, Real.sq_sqrt (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn
              ((Finset.mem_range.mp hl).trans_le hi))]
        rw [hsq_l, hsq_r] at h1
        have hsum_le_KT : ∑ l ∈ Finset.range i, kernelWeight K T n l ≤ KT := by
          rw [hKT_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun l hl _ ↦
            kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn (Finset.mem_range.mp hl)
        exact h1.trans (mul_le_mul_of_nonneg_right hsum_le_KT (Finset.sum_nonneg fun l hl ↦
          mul_nonneg (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn
            ((Finset.mem_range.mp hl).trans_le hi)) (sq_nonneg _)))
      have hLam_nn := S.schemeLambda_nonneg (gridPt_le_T S.hT.le S.hn hi) ω
      have hLam_le : S.schemeLambda (gridPt T n i) ω ≤
          GT + ∑ l ∈ Finset.range i,
            kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω := by
        rw [hvol]; exact add_le_add hg0_i_le le_rfl
      have hsq1 : (S.schemeLambda (gridPt T n i) ω) ^ 2 ≤
          (GT + ∑ l ∈ Finset.range i,
            kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω) ^ 2 := by nlinarith
      have hsq2 : (GT + ∑ l ∈ Finset.range i,
          kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω) ^ 2 ≤
          2 * GT ^ 2 + 2 * (∑ l ∈ Finset.range i,
            kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω) ^ 2 := by
        nlinarith [sq_nonneg (GT - ∑ l ∈ Finset.range i,
          kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω)]
      nlinarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ (2 : ℝ) by norm_num)]
    have hsum_int : Integrable (∑ l ∈ Finset.range i,
        fun ω ↦ kernelWeight K T n l * (S.schemeCount (gridPt T n (i - l)) ω) ^ 2) P :=
      integrable_finsetSum' _ fun l _ ↦
        ((S.memLp_schemeCount (gridPt_le_T S.hT.le S.hn
          ((Nat.sub_le i l).trans hi))).integrable_sq).const_mul _
    have hm := integral_mono (S.memLp_schemeLambda (gridPt_le_T S.hT.le S.hn hi)).integrable_sq
      ((integrable_const (2 * GT ^ 2)).add (hsum_int.const_mul (2 * KT)))
      fun ω ↦ by simpa [Finset.sum_apply] using hpw_grid ω
    change (∫ ω, (S.schemeLambda (gridPt T n i) ω) ^ 2 ∂P) ≤
      ∫ ω, 2 * GT ^ 2 + 2 * KT * (∑ l ∈ Finset.range i,
        fun ω'' ↦ kernelWeight K T n l * (S.schemeCount (gridPt T n (i - l)) ω'') ^ 2) ω ∂P at hm
    rw [integral_add (integrable_const _) (hsum_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hm
    have hsum_eq := integral_finsetSum (Finset.range i) fun l _ ↦
      ((S.memLp_schemeCount (gridPt_le_T S.hT.le S.hn
        ((Nat.sub_le i l).trans hi))).integrable_sq).const_mul (kernelWeight K T n l)
    simp_rw [Finset.sum_apply] at hm
    rw [hsum_eq] at hm
    have hsum_EN : ∑ l ∈ Finset.range i,
        ∫ ω, kernelWeight K T n l * (S.schemeCount (gridPt T n (i - l)) ω) ^ 2 ∂P ≤
        2 * KT + 4 * ∑ l ∈ Finset.range i,
          kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P := by
      have hstep : ∑ l ∈ Finset.range i,
          ∫ ω, kernelWeight K T n l * (S.schemeCount (gridPt T n (i - l)) ω) ^ 2 ∂P ≤
          ∑ l ∈ Finset.range i, kernelWeight K T n l *
            (2 + 4 * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P) :=
        Finset.sum_le_sum fun l hl ↦ by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (hEN_sq_le (gridPt_nonneg S.hT.le n (i - l))
              (gridPt_le_T S.hT.le S.hn ((Nat.sub_le i l).trans hi)))
            (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn ((Finset.mem_range.mp hl).trans_le hi))
      have hdist : ∑ l ∈ Finset.range i, kernelWeight K T n l *
          (2 + 4 * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P) =
          2 * (∑ l ∈ Finset.range i, kernelWeight K T n l) +
            4 * ∑ l ∈ Finset.range i,
              kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hsum_k : ∑ l ∈ Finset.range i, kernelWeight K T n l ≤ KT := by
        rw [hKT_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun l hl _ ↦
          kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn (Finset.mem_range.mp hl)
      linarith
    have hsum_EL_nn : 0 ≤ ∑ l ∈ Finset.range i,
        kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P :=
      Finset.sum_nonneg fun l hl ↦ mul_nonneg
        (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn ((Finset.mem_range.mp hl).trans_le hi))
        (integral_nonneg fun ω ↦ sq_nonneg _)
    have h8KT_le_C : 8 * KT ≤ C := by
      rw [hC_def]; dsimp only [GT, KT]; nlinarith [sq_nonneg GT, sq_nonneg KT]
    have hconst_le_C : 2 * GT ^ 2 + 4 * KT ^ 2 ≤ C := by
      rw [hC_def]; dsimp only [GT, KT]; linarith
    calc ∫ ω, (S.schemeLambda (gridPt T n i) ω) ^ 2 ∂P
        ≤ 2 * GT ^ 2 + 2 * KT * (2 * KT + 4 * ∑ l ∈ Finset.range i,
            kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P) :=
          hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_EN (by positivity)))
      _ = (2 * GT ^ 2 + 4 * KT ^ 2) + 8 * KT * ∑ l ∈ Finset.range i,
            kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P := by ring
      _ ≤ C + C * ∑ l ∈ Finset.range i,
            kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P :=
          add_le_add hconst_le_C (mul_le_mul_of_nonneg_right h8KT_le_C hsum_EL_nn)
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let M_n : ℝ := (Finset.range (n + 1)).sup' hne fun i ↦
    Real.exp (-θ * gridPt T n i) * ∫ ω, (S.schemeLambda (gridPt T n i) ω) ^ 2 ∂P
  have hMn_nonneg : 0 ≤ M_n := by
    have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    have hle := Finset.le_sup' (f := fun i ↦
      Real.exp (-θ * gridPt T n i) * ∫ ω, (S.schemeLambda (gridPt T n i) ω) ^ 2 ∂P) h0_mem
    have h0_eq : Real.exp (-θ * gridPt T n 0) *
        ∫ ω, (S.schemeLambda (gridPt T n 0) ω) ^ 2 ∂P = 0 := by simp [gridPt_zero]
    exact h0_eq.symm.le.trans hle
  have hMn_self : M_n ≤ C + (3 / 4) * M_n := by
    refine Finset.sup'_le hne _ fun i hi_mem ↦ ?_
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    have hexp_le_one : Real.exp (-θ * gridPt T n i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [gridPt_nonneg S.hT.le n i])
    have h1 := mul_le_mul_of_nonneg_left (hELam_grid i hi) (Real.exp_pos (-θ * gridPt T n i)).le
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-θ * gridPt T n i)) C, mul_assoc,
      Finset.mul_sum] at h1
    have hsum_exp : ∑ l ∈ Finset.range i, Real.exp (-θ * gridPt T n i) *
        (kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P) ≤
        M_n * ∑ l ∈ Finset.range n, Real.exp (-θ * gridPt T n l) * kernelWeight K T n l := by
      have hterm : ∀ l ∈ Finset.range i, Real.exp (-θ * gridPt T n i) *
          (kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P) ≤
          M_n * (Real.exp (-θ * gridPt T n l) * kernelWeight K T n l) := by
        intro l hl
        have hl_lt : l < i := Finset.mem_range.mp hl
        have hgrid_add : gridPt T n i = gridPt T n (i - l) + gridPt T n l := by
          rw [← gridPt_sub_gridPt T n l i hl_lt.le]; ring
        have hexp_split : Real.exp (-θ * gridPt T n i) =
            Real.exp (-θ * gridPt T n (i - l)) * Real.exp (-θ * gridPt T n l) := by
          rw [hgrid_add, ← Real.exp_add]; congr 1; ring
        have hil_mem : i - l ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.sub_le i l).trans hi))
        have hle_Mn : Real.exp (-θ * gridPt T n (i - l)) *
            ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P ≤ M_n :=
          Finset.le_sup' (f := fun k ↦
            Real.exp (-θ * gridPt T n k) * ∫ ω, (S.schemeLambda (gridPt T n k) ω) ^ 2 ∂P) hil_mem
        have hkl_nn : 0 ≤ Real.exp (-θ * gridPt T n l) * kernelWeight K T n l :=
          mul_nonneg (Real.exp_pos _).le
            (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn (hl_lt.trans_le hi))
        calc Real.exp (-θ * gridPt T n i) *
              (kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P)
            = (Real.exp (-θ * gridPt T n (i - l)) *
                ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P) *
                (Real.exp (-θ * gridPt T n l) * kernelWeight K T n l) := by
              rw [hexp_split]; ring
          _ ≤ M_n * (Real.exp (-θ * gridPt T n l) * kernelWeight K T n l) :=
              mul_le_mul_of_nonneg_right hle_Mn hkl_nn
      calc ∑ l ∈ Finset.range i, Real.exp (-θ * gridPt T n i) *
              (kernelWeight K T n l * ∫ ω, (S.schemeLambda (gridPt T n (i - l)) ω) ^ 2 ∂P)
          ≤ ∑ l ∈ Finset.range i, M_n * (Real.exp (-θ * gridPt T n l) * kernelWeight K T n l) :=
            Finset.sum_le_sum hterm
        _ = M_n * ∑ l ∈ Finset.range i, Real.exp (-θ * gridPt T n l) * kernelWeight K T n l := by
            rw [← Finset.mul_sum]
        _ ≤ M_n * ∑ l ∈ Finset.range n, Real.exp (-θ * gridPt T n l) * kernelWeight K T n l :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
              fun l hl _ ↦ mul_nonneg (Real.exp_pos _).le
                (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn (Finset.mem_range.mp hl))) hMn_nonneg
    calc Real.exp (-θ * gridPt T n i) * ∫ ω, (S.schemeLambda (gridPt T n i) ω) ^ 2 ∂P
        ≤ C * Real.exp (-θ * gridPt T n i) + C * (M_n * ∑ l ∈ Finset.range n,
            Real.exp (-θ * gridPt T n l) * kernelWeight K T n l) :=
          h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_exp hC_pos.le))
      _ = C * Real.exp (-θ * gridPt T n i) + (C * ∑ l ∈ Finset.range n,
            Real.exp (-θ * gridPt T n l) * kernelWeight K T n l) * M_n := by ring
      _ ≤ C * 1 + (3 / 4) * M_n :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_le_one hC_pos.le)
            (mul_le_mul_of_nonneg_right h_small hMn_nonneg)
      _ = C + (3 / 4) * M_n := by ring
  have hMn_le : M_n ≤ 4 * C := by linarith
  have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hT_le_Mn : Real.exp (-θ * T) * ∫ ω, (S.schemeLambda T ω) ^ 2 ∂P ≤ M_n := by
    have hle := Finset.le_sup' (f := fun i ↦
      Real.exp (-θ * gridPt T n i) * ∫ ω, (S.schemeLambda (gridPt T n i) ω) ^ 2 ∂P) hn_mem
    rwa [gridPt_self T hn_ne] at hle
  have hT_le : Real.exp (-θ * T) * ∫ ω, (S.schemeLambda T ω) ^ 2 ∂P ≤ 4 * C :=
    hT_le_Mn.trans hMn_le
  have hmul := mul_le_mul_of_nonneg_left hT_le (Real.exp_pos (θ * T)).le
  have hexp_cancel : Real.exp (θ * T) * (Real.exp (-θ * T) * ∫ ω, (S.schemeLambda T ω) ^ 2 ∂P) =
      ∫ ω, (S.schemeLambda T ω) ^ 2 ∂P := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : θ * T + -θ * T = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  linarith

private noncomputable def rawUniformLambdaSqBound {T : ℝ} (hT : 0 < T) (g₀ : ℝ → ℝ)
    {K : ℝ → ℝ} (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) : ℝ :=
  let C : ℝ := 2 * (∫ s in (0 : ℝ)..T, g₀ s) ^ 2 +
    4 * (∫ s in (0 : ℝ)..T, K s) ^ 2 + 8 * (∫ s in (0 : ℝ)..T, K s) + 1
  have hKT_nn : 0 ≤ ∫ s in (0 : ℝ)..T, K s :=
    intervalIntegral.integral_nonneg hT.le fun s hs ↦ hK_nonneg s hs
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let hex := exists_theta_n1_volterra hT hK_nonneg hK_int hC_pos
  let θ := hex.choose
  let n₁ := hex.choose_spec.choose
  max (4 * C * Real.exp (θ * T))
    (∑ m ∈ Finset.range n₁, finiteStepLambdaSqBound g₀ K T m)

private lemma rawUniformLambdaSqBound_nonneg {T : ℝ} (hT : 0 < T) (g₀ : ℝ → ℝ)
    {K : ℝ → ℝ} (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    0 ≤ rawUniformLambdaSqBound hT g₀ hK_nonneg hK_int := by
  unfold rawUniformLambdaSqBound
  exact le_max_of_le_right (Finset.sum_nonneg fun m _ ↦ finiteStepLambdaSqBound_nonneg g₀ K T m)

private lemma integral_schemeLambda_T_sq_le_rawUniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ}
    (S : HawkesIviScheme P T g₀ K n) :
    ∫ ω, (S.schemeLambda T ω) ^ 2 ∂P ≤
      rawUniformLambdaSqBound S.hT g₀ S.hK_nonneg S.hK_int := by
  let C : ℝ := 2 * (∫ s in (0 : ℝ)..T, g₀ s) ^ 2 +
    4 * (∫ s in (0 : ℝ)..T, K s) ^ 2 + 8 * (∫ s in (0 : ℝ)..T, K s) + 1
  have hKT_nn : 0 ≤ ∫ s in (0 : ℝ)..T, K s :=
    intervalIntegral.integral_nonneg S.hT.le fun s hs ↦ S.hK_nonneg s hs
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let hex := exists_theta_n1_volterra S.hT S.hK_nonneg S.hK_int hC_pos
  let θ := hex.choose
  let n₁ := hex.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec
  unfold rawUniformLambdaSqBound
  rcases lt_or_ge n n₁ with hlt | hge
  · refine (integral_schemeLambda_T_sq_le_finiteStepBound S).trans (le_trans ?_ (le_max_right _ _))
    exact Finset.single_le_sum (fun m _ ↦ finiteStepLambdaSqBound_nonneg g₀ K T m)
      (Finset.mem_range.mpr hlt)
  · refine (integral_schemeLambda_T_sq_le_volterra S rfl hspec.1 (hspec.2.2 n hge)).trans
      (le_max_left _ _)

/-- Uniform `L²` bound on `sup_{0 ≤ t ≤ T} (Λ_t^n)^2` across all grid sizes `n` and all
probability space realizations `S : HawkesIviScheme P T g₀ K n`. -/
theorem exists_uniform_bound_schemeLambda_sq.{u} {T : ℝ} (hT : 0 < T)
    {g₀ K : ℝ → ℝ} (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (n : ℕ) (S : HawkesIviScheme P T g₀ K n),
      ∫ ω, (sSup ((fun t ↦ S.schemeLambda t ω) '' Icc 0 T)) ^ 2 ∂P ≤ C₂ ∧
        ∫ ω, (supAbsFunctional (S.schemeLambdaD01 ω)) ^ 2 ∂P ≤ C₂ ∧
        ∫ ω, (S.schemeLambda T ω) ^ 2 ∂P ≤ C₂ := by
  refine ⟨rawUniformLambdaSqBound hT g₀ hK_nonneg hK_int,
    rawUniformLambdaSqBound_nonneg hT g₀ hK_nonneg hK_int, ?_⟩
  intro Ω _ P _ n S
  have hT_bound := integral_schemeLambda_T_sq_le_rawUniform S
  have heq1 : (fun ω ↦ (sSup ((fun t ↦ S.schemeLambda t ω) '' Icc 0 T)) ^ 2) =
      fun ω ↦ (S.schemeLambda T ω) ^ 2 := by ext ω; rw [S.sSup_schemeLambda_Icc]
  have heq2 : (fun ω ↦ (supAbsFunctional (S.schemeLambdaD01 ω)) ^ 2) =
      fun ω ↦ (S.schemeLambda T ω) ^ 2 := by ext ω; rw [S.supAbsFunctional_schemeLambdaD01]
  rw [heq1, heq2]; exact ⟨hT_bound, hT_bound, hT_bound⟩

/-- Uniform `L¹` bound on `sup_{0 ≤ t ≤ T} Λ_t^n` across all grid sizes `n` and all
probability space realizations `S : HawkesIviScheme P T g₀ K n`. -/
theorem exists_uniform_bound_schemeLambda.{u} {T : ℝ} (hT : 0 < T)
    {g₀ K : ℝ → ℝ} (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (n : ℕ) (S : HawkesIviScheme P T g₀ K n),
      ∫ ω, sSup ((fun t ↦ S.schemeLambda t ω) '' Icc 0 T) ∂P ≤ C₁ ∧
        ∫ ω, supAbsFunctional (S.schemeLambdaD01 ω) ∂P ≤ C₁ ∧
        ∫ ω, S.schemeLambda T ω ∂P ≤ C₁ := by
  obtain ⟨C₂, _, hC₂⟩ := exists_uniform_bound_schemeLambda_sq.{u} (g₀ := g₀) hT hK_nonneg hK_int
  refine ⟨1 + C₂, by linarith, ?_⟩
  intro Ω _ P _ n S
  have hL_int := (S.memLp_schemeLambda le_rfl).integrable one_le_two
  have hL_sq := (S.memLp_schemeLambda le_rfl).integrable_sq
  have hm := integral_mono hL_int ((integrable_const (1 : ℝ)).add hL_sq) fun ω ↦
    show S.schemeLambda T ω ≤ 1 + (S.schemeLambda T ω) ^ 2 by
      nlinarith [sq_nonneg (S.schemeLambda T ω - 1 / 2)]
  change (∫ ω, S.schemeLambda T ω ∂P) ≤ ∫ ω, (1 : ℝ) + (S.schemeLambda T ω) ^ 2 ∂P at hm
  rw [integral_add (integrable_const (1 : ℝ)) hL_sq, integral_const, probReal_univ,
    one_smul] at hm
  have hT_bound : ∫ ω, S.schemeLambda T ω ∂P ≤ 1 + C₂ :=
    hm.trans (add_le_add le_rfl (hC₂ P n S).2.2)
  have heq1 : (fun ω ↦ sSup ((fun t ↦ S.schemeLambda t ω) '' Icc 0 T)) = S.schemeLambda T :=
    funext S.sSup_schemeLambda_Icc
  have heq2 : (fun ω ↦ supAbsFunctional (S.schemeLambdaD01 ω)) = S.schemeLambda T :=
    funext S.supAbsFunctional_schemeLambdaD01
  rw [heq1, heq2]; exact ⟨hT_bound, hT_bound, hT_bound⟩

/-- Uniform boundedness of `𝔼[sup_{0 ≤ t ≤ T} (Λ_t^{ν_i})^2]` for any indexed family of Hawkes iVi
schemes. -/
theorem bddAbove_range_integral_sup_schemeLambda_sq {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {ν : ι → ℕ} (S : ∀ i, HawkesIviScheme (P i) T g₀ K (ν i)) :
    BddAbove (Set.range fun i ↦
      ∫ ω, (sSup ((fun t ↦ (S i).schemeLambda t ω) '' Icc 0 T)) ^ 2 ∂(P i)) := by
  obtain ⟨C₂, _, hC₂⟩ := exists_uniform_bound_schemeLambda_sq (g₀ := g₀) hT hK_nonneg hK_int
  exact ⟨C₂, by rintro _ ⟨i, rfl⟩; exact (hC₂ (P i) (ν i) (S i)).1⟩

/-- Uniform boundedness of `𝔼[sup_{0 ≤ t ≤ T} Λ_t^{ν_i}]` for any indexed family of Hawkes iVi
schemes. -/
theorem bddAbove_range_integral_sup_schemeLambda {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {ν : ι → ℕ} (S : ∀ i, HawkesIviScheme (P i) T g₀ K (ν i)) :
    BddAbove (Set.range fun i ↦
      ∫ ω, sSup ((fun t ↦ (S i).schemeLambda t ω) '' Icc 0 T) ∂(P i)) := by
  obtain ⟨C₁, _, hC₁⟩ := exists_uniform_bound_schemeLambda (g₀ := g₀) hT hK_nonneg hK_int
  exact ⟨C₁, by rintro _ ⟨i, rfl⟩; exact (hC₁ (P i) (ν i) (S i)).1⟩

/-- Uniform `L²` bound on `sup_{0 ≤ t ≤ T} |Z_t^n|^2` across all grid sizes `n` and all
probability space realizations `S : HawkesIviScheme P T g₀ K n`. -/
theorem exists_uniform_bound_schemeZ_sq.{u} {T : ℝ} (hT : 0 < T)
    {g₀ K : ℝ → ℝ} (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ C_Z : ℝ, 0 ≤ C_Z ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (n : ℕ) (S : HawkesIviScheme P T g₀ K n),
      ∫ ω, (supAbsFunctional (S.schemeZD01 ω)) ^ 2 ∂P ≤ C_Z ∧
        ∫ ω, (sSup ((fun t ↦ |S.schemeZ t ω|) '' Icc 0 T)) ^ 2 ∂P ≤ C_Z := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_uniform_bound_schemeLambda.{u} (g₀ := g₀) hT hK_nonneg hK_int
  refine ⟨4 * C₁, by positivity, ?_⟩
  intro Ω _ P _ n S
  obtain ⟨h1, h2⟩ := S.integral_sup_schemeZ_sq_le
  have hk0_nn : 0 ≤ kernelWeight K T n 0 := kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn S.hn
  have hc_le : kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2 ≤ 1 := by
    nlinarith [S.hk0, hk0_nn]
  have hEL_nn : 0 ≤ ∫ ω, S.schemeLambda T ω ∂P :=
    integral_nonneg fun ω ↦ S.schemeLambda_nonneg le_rfl ω
  have hZ_bound : ∫ ω, (supAbsFunctional (S.schemeZD01 ω)) ^ 2 ∂P ≤ 4 * C₁ := by
    calc ∫ ω, (supAbsFunctional (S.schemeZD01 ω)) ^ 2 ∂P
        ≤ 4 * (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
            ∫ ω, S.schemeLambda T ω ∂P := h1.trans_eq h2
      _ ≤ 4 * 1 * ∫ ω, S.schemeLambda T ω ∂P := by gcongr
      _ ≤ 4 * C₁ := by linarith [(hC₁ P n S).2.2]
  have heq : (fun ω ↦ (sSup ((fun t ↦ |S.schemeZ t ω|) '' Icc 0 T)) ^ 2) =
      fun ω ↦ (supAbsFunctional (S.schemeZD01 ω)) ^ 2 := by
    ext ω; rw [S.sSup_abs_schemeZ_Icc]
  rw [heq]; exact ⟨hZ_bound, hZ_bound⟩

/-- Uniform boundedness of `𝔼[sup_{0 ≤ t ≤ T} |Z_t^{ν_i}|^2]` for any indexed family of Hawkes iVi
schemes. -/
theorem bddAbove_range_integral_sup_schemeZ_sq {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {ν : ι → ℕ} (S : ∀ i, HawkesIviScheme (P i) T g₀ K (ν i)) :
    BddAbove (Set.range fun i ↦
      ∫ ω, (supAbsFunctional ((S i).schemeZD01 ω)) ^ 2 ∂(P i)) := by
  obtain ⟨C_Z, _, hCZ⟩ := exists_uniform_bound_schemeZ_sq (g₀ := g₀) hT hK_nonneg hK_int
  exact ⟨C_Z, by rintro _ ⟨i, rfl⟩; exact (hCZ (P i) (ν i) (S i)).1⟩

/-- Uniform `L²` bound on `sup_{0 ≤ t ≤ T} (N_t^n)^2` across all grid sizes `n` and all
probability space realizations `S : HawkesIviScheme P T g₀ K n`. -/
theorem exists_uniform_bound_schemeCount_sq.{u} {T : ℝ} (hT : 0 < T)
    {g₀ K : ℝ → ℝ} (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ C_N₂ : ℝ, 0 ≤ C_N₂ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (n : ℕ) (S : HawkesIviScheme P T g₀ K n),
      ∫ ω, (supAbsFunctional (S.schemeCountD01 ω)) ^ 2 ∂P ≤ C_N₂ ∧
        ∫ ω, (sSup ((fun t ↦ S.schemeCount t ω) '' Icc 0 T)) ^ 2 ∂P ≤ C_N₂ ∧
        ∫ ω, (S.schemeCount T ω) ^ 2 ∂P ≤ C_N₂ := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    exists_uniform_bound_schemeLambda_sq.{u} (g₀ := g₀) hT hK_nonneg hK_int
  obtain ⟨C_Z, hCZ_nn, hCZ⟩ :=
    exists_uniform_bound_schemeZ_sq.{u} (g₀ := g₀) hT hK_nonneg hK_int
  refine ⟨2 * C_Z + 2 * C₂, by positivity, ?_⟩
  intro Ω _ P _ n S
  have hZ_sup_sq := S.memLp_supAbsFunctional_schemeZD01.integrable_sq
  have hL_sq := (S.memLp_schemeLambda le_rfl).integrable_sq
  have hpw : ∀ ω, (S.schemeCount T ω) ^ 2 ≤
      2 * (supAbsFunctional (S.schemeZD01 ω)) ^ 2 + 2 * (S.schemeLambda T ω) ^ 2 := fun ω ↦ by
    have h_id : S.schemeCount T ω = S.schemeZ T ω + S.schemeLambda T ω := by
      rw [S.schemeZ_def]; ring
    have hZ_le : |S.schemeZ T ω| ≤ supAbsFunctional (S.schemeZD01 ω) := by
      rw [S.supAbsFunctional_schemeZD01]
      have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      have hle := Finset.le_sup' (f := fun k ↦ |S.schemeZ (gridPt T n k) ω|) hn_mem
      rwa [gridPt_self T (Nat.one_le_iff_ne_zero.mp S.hn)] at hle
    have hZ_sq_le : (S.schemeZ T ω) ^ 2 ≤ (supAbsFunctional (S.schemeZD01 ω)) ^ 2 := by
      rw [← sq_abs (S.schemeZ T ω)]
      nlinarith [abs_nonneg (S.schemeZ T ω), supAbsFunctional_nonneg (S.schemeZD01 ω)]
    have h1 : (S.schemeCount T ω) ^ 2 ≤ 2 * (S.schemeZ T ω) ^ 2 + 2 * (S.schemeLambda T ω) ^ 2 := by
      rw [h_id]; nlinarith [sq_nonneg (S.schemeZ T ω - S.schemeLambda T ω)]
    linarith
  have hm := integral_mono (S.memLp_schemeCount le_rfl).integrable_sq
    ((hZ_sup_sq.const_mul 2).add (hL_sq.const_mul 2)) hpw
  change (∫ ω, (S.schemeCount T ω) ^ 2 ∂P) ≤
    ∫ ω, 2 * (supAbsFunctional (S.schemeZD01 ω)) ^ 2 + 2 * (S.schemeLambda T ω) ^ 2 ∂P at hm
  rw [integral_add (hZ_sup_sq.const_mul 2) (hL_sq.const_mul 2), integral_const_mul,
    integral_const_mul] at hm
  have hT_bound : ∫ ω, (S.schemeCount T ω) ^ 2 ∂P ≤ 2 * C_Z + 2 * C₂ := by
    linarith [(hCZ P n S).1, (hC₂ P n S).2.2]
  have heq1 : (fun ω ↦ (supAbsFunctional (S.schemeCountD01 ω)) ^ 2) =
      fun ω ↦ (S.schemeCount T ω) ^ 2 := by ext ω; rw [S.supAbsFunctional_schemeCountD01]
  have heq2 : (fun ω ↦ (sSup ((fun t ↦ S.schemeCount t ω) '' Icc 0 T)) ^ 2) =
      fun ω ↦ (S.schemeCount T ω) ^ 2 := by ext ω; rw [S.sSup_schemeCount_Icc]
  rw [heq1, heq2]; exact ⟨hT_bound, hT_bound, hT_bound⟩

/-- Uniform `L¹` bound on `sup_{0 ≤ t ≤ T} N_t^n` across all grid sizes `n` and all
probability space realizations `S : HawkesIviScheme P T g₀ K n`. -/
theorem exists_uniform_bound_schemeCount.{u} {T : ℝ} (hT : 0 < T)
    {g₀ K : ℝ → ℝ} (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (n : ℕ) (S : HawkesIviScheme P T g₀ K n),
      ∫ ω, supAbsFunctional (S.schemeCountD01 ω) ∂P ≤ C_N ∧
        ∫ ω, sSup ((fun t ↦ S.schemeCount t ω) '' Icc 0 T) ∂P ≤ C_N ∧
        ∫ ω, S.schemeCount T ω ∂P ≤ C_N := by
  obtain ⟨C_N₂, _, hCN₂⟩ := exists_uniform_bound_schemeCount_sq.{u} (g₀ := g₀) hT hK_nonneg hK_int
  refine ⟨1 + C_N₂, by linarith, ?_⟩
  intro Ω _ P _ n S
  have hN_int := (S.memLp_schemeCount le_rfl).integrable one_le_two
  have hN_sq := (S.memLp_schemeCount le_rfl).integrable_sq
  have hm := integral_mono hN_int ((integrable_const (1 : ℝ)).add hN_sq) fun ω ↦
    show S.schemeCount T ω ≤ 1 + (S.schemeCount T ω) ^ 2 by
      nlinarith [sq_nonneg (S.schemeCount T ω - 1 / 2)]
  change (∫ ω, S.schemeCount T ω ∂P) ≤ ∫ ω, (1 : ℝ) + (S.schemeCount T ω) ^ 2 ∂P at hm
  rw [integral_add (integrable_const (1 : ℝ)) hN_sq, integral_const, probReal_univ,
    one_smul] at hm
  have hT_bound : ∫ ω, S.schemeCount T ω ∂P ≤ 1 + C_N₂ :=
    hm.trans (add_le_add le_rfl (hCN₂ P n S).2.2)
  have heq1 : (fun ω ↦ supAbsFunctional (S.schemeCountD01 ω)) = S.schemeCount T :=
    funext S.supAbsFunctional_schemeCountD01
  have heq2 : (fun ω ↦ sSup ((fun t ↦ S.schemeCount t ω) '' Icc 0 T)) = S.schemeCount T :=
    funext S.sSup_schemeCount_Icc
  rw [heq1, heq2]; exact ⟨hT_bound, hT_bound, hT_bound⟩

/-- Uniform boundedness of `𝔼[sup_{0 ≤ t ≤ T} (N_t^{ν_i})^2]` for any indexed family of Hawkes iVi
schemes. -/
theorem bddAbove_range_integral_sup_schemeCount_sq {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {ν : ι → ℕ} (S : ∀ i, HawkesIviScheme (P i) T g₀ K (ν i)) :
    BddAbove (Set.range fun i ↦
      ∫ ω, (supAbsFunctional ((S i).schemeCountD01 ω)) ^ 2 ∂(P i)) := by
  obtain ⟨C_N₂, _, hCN₂⟩ := exists_uniform_bound_schemeCount_sq (g₀ := g₀) hT hK_nonneg hK_int
  exact ⟨C_N₂, by rintro _ ⟨i, rfl⟩; exact (hCN₂ (P i) (ν i) (S i)).1⟩

/-- Uniform boundedness of `𝔼[sup_{0 ≤ t ≤ T} N_t^{ν_i}]` for any indexed family of Hawkes iVi
schemes. -/
theorem bddAbove_range_integral_sup_schemeCount {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {ν : ι → ℕ} (S : ∀ i, HawkesIviScheme (P i) T g₀ K (ν i)) :
    BddAbove (Set.range fun i ↦
      ∫ ω, supAbsFunctional ((S i).schemeCountD01 ω) ∂(P i)) := by
  obtain ⟨C_N, _, hCN⟩ := exists_uniform_bound_schemeCount (g₀ := g₀) hT hK_nonneg hK_int
  exact ⟨C_N, by rintro _ ⟨i, rfl⟩; exact (hCN (P i) (ν i) (S i)).1⟩

end UniformBounds

end Papers.arxiv_2511_13554
