module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06711.ProductMoments

import Papers.arxiv_2502_06711.BilinearConcentration

/-!
# Positive-Part Fluctuation Bounds for Random Matrix Products

This module establishes the positive-part mean-square fluctuation bound for row sums of
$2\alpha$-th powers of entries of `randomMatrixProd` in balanced dimension
regimes (`\label{l.fluct.alpha}`).

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `exists_const_posPart_sq_row_rpow_randomMatrixProd`: mean-square bound on the
  positive part of row sums of $2\alpha$-powers of entries in balanced dimension regimes
  ($\alpha \ge 1$).

## Source correspondence

Formalizes `\label{l.fluct.alpha}` of Jean-Christophe Mourrat, *Operator $\ell^\infty \to
\ell^\infty$ norm of
products of random matrices with iid entries* (`arXiv:2502.06711`), `matrix_norms.tex`:

* `\label{l.fluct.alpha}`, `\label{e.fluct.alpha}` (lines 899--955):
  `exists_const_posPart_sq_row_rpow_randomMatrixProd`.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2502_06711

/-! ### 1. Positive-Part Mean-Square Fluctuation Bound  -/

section PosPartFluctuation

private lemma row_rpow_sum_sub_mean_base_le {α : ℝ} (hα : 1 ≤ α) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ} (hn : 1 ≤ n) (X : Fin n → Ω → ℝ),
        iIndepFun X μ →
        (∀ j, IdentDistrib (X j) (X ⟨0, hn⟩) μ μ) →
        MemLp (X ⟨0, hn⟩) (ENNReal.ofReal (4 * α)) μ →
        ∫ ω, (∑ j : Fin n, (|X j ω| ^ (2 * α) - ∫ ω', |X j ω'| ^ (2 * α) ∂μ)) ^ 2 ∂μ ≤
          K₀ * (n : ℝ) * ∫ ω, |X ⟨0, hn⟩ ω| ^ (4 * α) ∂μ := by
  have h4α0 : 0 < 4 * α := by linarith
  have h2α0 : 0 < 2 * α := by linarith
  refine ⟨1, zero_le_one, ?_⟩
  intro Ω _ μ _ n hn X hindep hiid hmom
  let m2α : ℝ := ∫ ω, |X ⟨0, hn⟩ ω| ^ (2 * α) ∂μ
  let M4α : ℝ := ∫ ω, |X ⟨0, hn⟩ ω| ^ (4 * α) ∂μ
  have hX_Lp : ∀ j : Fin n, MemLp (X j) (ENNReal.ofReal (4 * α)) μ :=
    fun j ↦ (hiid j).symm.memLp_snd hmom
  have hX_2α_Lp : ∀ j : Fin n, MemLp (fun ω ↦ |X j ω| ^ (2 * α)) 2 μ := fun j ↦ by
    have h := (memLp_rpow_of_memLp_abs h2α0 h4α0 (hX_Lp j)).mono_exponent
      (ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ (4 * α) / (2 * α) by
        rw [le_div_iff₀ h2α0]; linarith))
    rwa [show ENNReal.ofReal 2 = 2 by norm_num] at h
  let Z : Fin n → Ω → ℝ := fun j ω ↦ |X j ω| ^ (2 * α) - m2α
  have hZ_L2 : ∀ j : Fin n, MemLp (Z j) 2 μ := fun j ↦ (hX_2α_Lp j).sub (memLp_const m2α)
  have hZ_indep : iIndepFun Z μ :=
    hindep.comp (fun _ (x : ℝ) ↦ |x| ^ (2 * α) - m2α)
      fun _ ↦ (measurable_abs_rpow (2 * α)).sub measurable_const
  have hZ_mean : ∀ j : Fin n, ∫ ω, Z j ω ∂μ = 0 := fun j ↦ by
    dsimp only [Z]
    rw [integral_sub ((hX_2α_Lp j).integrable one_le_two) (integrable_const m2α),
      identDistrib_integral_abs_rpow (hiid j) (2 * α), integral_const, probReal_univ,
      one_smul, sub_self]
  have hpyth := integral_sq_sum_of_iIndepFun Finset.univ hZ_indep (fun j _ ↦ hZ_mean j)
    (fun j _ ↦ hZ_L2 j)
  have hZ_sq_le : ∀ j : Fin n, ∫ ω, (Z j ω) ^ 2 ∂μ ≤ M4α := fun j ↦ by
    have hX_4α_int : Integrable (fun ω ↦ |X j ω| ^ (4 * α)) μ :=
      integrable_abs_rpow_of_memLp h4α0 (hX_Lp j)
    have hX_2α_int : Integrable (fun ω ↦ |X j ω| ^ (2 * α)) μ :=
      (hX_2α_Lp j).integrable one_le_two
    have h1 : Integrable (fun ω ↦ |X j ω| ^ (4 * α) - 2 * m2α * |X j ω| ^ (2 * α)) μ :=
      hX_4α_int.sub (hX_2α_int.const_mul _)
    have hexp : (fun ω ↦ (Z j ω) ^ 2) =
        fun ω ↦ (|X j ω| ^ (4 * α) - 2 * m2α * |X j ω| ^ (2 * α)) + m2α ^ 2 := by
      ext ω
      dsimp only [Z]
      have hsq : (|X j ω| ^ (2 * α)) ^ 2 = |X j ω| ^ (4 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        push_cast; ring_nf
      linear_combination hsq
    rw [hexp, integral_add h1 (integrable_const _),
      integral_sub hX_4α_int (hX_2α_int.const_mul _),
      integral_const_mul, identDistrib_integral_abs_rpow (hiid j) (4 * α),
      identDistrib_integral_abs_rpow (hiid j) (2 * α),
      integral_const, probReal_univ, one_smul]
    linarith [sq_nonneg m2α]
  have hLHS_eq :
      (fun ω ↦ (∑ j : Fin n, (|X j ω| ^ (2 * α) - ∫ ω', |X j ω'| ^ (2 * α) ∂μ)) ^ 2) =
      fun ω ↦ (∑ j : Fin n, Z j ω) ^ 2 := by
    ext ω; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [identDistrib_integral_abs_rpow (hiid j) (2 * α)]
  rw [hLHS_eq, hpyth, one_mul]
  calc ∑ j : Fin n, ∫ ω, (Z j ω) ^ 2 ∂μ
      ≤ (Finset.univ : Finset (Fin n)).card • M4α :=
        Finset.sum_le_card_nsmul Finset.univ _ M4α fun j _ ↦ hZ_sq_le j
    _ = (n : ℝ) * M4α := by simp

private lemma cond_concentration_alpha_one_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 ≤ α) {d m_last : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m_last)
    (a : Fin d → ℝ) (B : Fin d → Fin m_last → Ω → ℝ)
    (hB_indep : iIndepFun (Function.uncurry B) μ)
    (hB_mean : ∀ j k, ∫ ω, B j k ω ∂μ = 0)
    (hB_iid : ∀ j k, IdentDistrib (B j k) (B ⟨0, hd⟩ ⟨0, hm⟩) μ μ)
    (hB_Lp : MemLp (B ⟨0, hd⟩ ⟨0, hm⟩) (ENNReal.ofReal (4 * α)) μ)
    {K₂ : ℝ} (hK₂ : ∀ {m n : ℕ} (a' : Fin m → Fin n → ℝ) (B' : Fin m → Fin n → Ω → ℝ),
      iIndepFun (Function.uncurry B') μ →
      (∀ j k, ∫ ω, B' j k ω ∂μ = 0) →
      (∀ j k, MemLp (B' j k) (ENNReal.ofReal (2 * 1 * (2 * α))) μ) →
      ∫ ω, |(∑ k : Fin n, |∑ j : Fin m, a' j k * B' j k ω| ^ (2 * α)) -
          ∫ ω', (∑ k : Fin n, |∑ j : Fin m, a' j k * B' j k ω'| ^ (2 * α)) ∂μ| ^
            (2 * (1 : ℝ)) ∂μ ≤
        K₂ * (m : ℝ) ^ (1 * (2 * α) - 1) * (n : ℝ) ^ ((1 : ℝ) - 1) *
          ∑ j : Fin m, ∑ k : Fin n, |a' j k| ^ (2 * 1 * (2 * α)) *
            ∫ ω, |B' j k ω| ^ (2 * 1 * (2 * α)) ∂μ)
    (E₀ : ℝ) (hE₀ : ∀ k : Fin m_last, ∫ ω, |∑ j : Fin d, a j * B j k ω| ^ (2 * α) ∂μ = E₀) :
    ∫ ω, (∑ k : Fin m_last, (|∑ j : Fin d, a j * B j k ω| ^ (2 * α) - E₀)) ^ 2 ∂μ ≤
      K₂ * (d : ℝ) ^ (2 * α - 1) * (m_last : ℝ) *
        (∑ j : Fin d, |a j| ^ (4 * α)) * ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (4 * α) ∂μ := by
  have h2α0 : 0 < 2 * α := by linarith
  have hB_all : ∀ j k, MemLp (B j k) (ENNReal.ofReal (2 * 1 * (2 * α))) μ := fun j k ↦ by
    rw [show 2 * 1 * (2 * α) = 4 * α by ring]
    exact (hB_iid j k).symm.memLp_snd hB_Lp
  have hterm_int : ∀ k : Fin m_last,
      Integrable (fun ω ↦ |∑ j : Fin d, a j * B j k ω| ^ (2 * α)) μ := fun k ↦
    integrable_abs_rpow_of_memLp h2α0
      ((memLp_finsetSum Finset.univ fun j _ ↦
        ((hB_iid j k).symm.memLp_snd hB_Lp).const_mul (a j)).mono_exponent
        (ENNReal.ofReal_le_ofReal (by linarith)))
  have hX_mean : ∫ ω', (∑ k : Fin m_last, |∑ j : Fin d, a j * B j k ω'| ^ (2 * α)) ∂μ =
      (m_last : ℝ) * E₀ := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    simp_rw [hE₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLHS :
      (fun ω ↦ (∑ k : Fin m_last, (|∑ j : Fin d, a j * B j k ω| ^ (2 * α) - E₀)) ^ 2) =
      fun ω ↦ |(∑ k : Fin m_last, |∑ j : Fin d, a j * B j k ω| ^ (2 * α)) -
        ∫ ω', (∑ k : Fin m_last, |∑ j : Fin d, a j * B j k ω'| ^ (2 * α)) ∂μ| ^
          (2 * (1 : ℝ)) := by
    ext ω
    rw [hX_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Real.rpow_two, sq_abs]
  have hconc := hK₂ (fun j _ ↦ a j) B hB_indep hB_mean hB_all
  have hrhs : (∑ j : Fin d, ∑ k : Fin m_last,
        |a j| ^ (2 * 1 * (2 * α)) * ∫ ω, |B j k ω| ^ (2 * 1 * (2 * α)) ∂μ) =
      (m_last : ℝ) * (∑ j : Fin d, |a j| ^ (4 * α)) *
        ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (4 * α) ∂μ := by
    have hm_eq : ∀ j k, ∫ ω, |B j k ω| ^ (2 * 1 * (2 * α)) ∂μ =
        ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (4 * α) ∂μ := fun j k ↦ by
      rw [show 2 * 1 * (2 * α) = 4 * α by ring]
      exact identDistrib_integral_abs_rpow (hB_iid j k) (4 * α)
    simp only [hm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [← Finset.sum_mul, show (2 : ℝ) * 1 * (2 * α) = 4 * α by ring]
    ring
  rw [hLHS]
  refine hconc.trans_eq ?_
  rw [hrhs, show (1 : ℝ) * (2 * α) - 1 = 2 * α - 1 by ring, show (1 : ℝ) - 1 = 0 by ring,
    Real.rpow_zero, mul_one]
  ring

/-- Mean-square bound for the positive part of row sums of $2\alpha$-powers of entries of
`randomMatrixProd` ($\alpha \ge 1$) in balanced dimension regimes. -/
theorem exists_const_posPart_sq_row_rpow_randomMatrixProd
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 ≤ α) (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ),
        (∀ q, 1 ≤ dims q) →
        (∀ q q', (dims q : ℝ) ≤ C₀ * (dims q' : ℝ)) →
        iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ →
        (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) →
        (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) →
        (∀ r, MemLp (A r 0 0) (ENNReal.ofReal (4 * α)) μ) →
        ∀ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩),
          let P := randomMatrixProd A dims
          let n : ℝ := (dims ⟨0, Nat.zero_lt_succ p⟩ : ℝ)
          ∫ ω, (max (∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩),
              (|P ω i j| ^ (2 * α) -
                C * n ^ (((p - 1 : ℕ) : ℝ) * α) *
                  ∏ r : Fin p, ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ)) 0) ^ 2 ∂μ ≤
            C * n ^ (2 * α * ((p - 1 : ℕ) : ℝ) + 1) *
              ∏ r : Fin p, ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨K₀, hK₀0, hK₀⟩ := row_rpow_sum_sub_mean_base_le hα
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_const_concentration_sum_rpow (α := 1) (γ := 2 * α)
    le_rfl (by linarith)
  obtain ⟨K_ros, hKros0, hKros⟩ := single_step_linear_rpow_le (α := α) (by linarith)
  have h4α0 : 0 < 4 * α := by linarith
  have h2α0 : 0 < 2 * α := by linarith
  have h2α_le_4α : ENNReal.ofReal (2 * α) ≤ ENNReal.ofReal (4 * α) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  let C₀' : ℝ := max C₀ 1
  have hC₀'_ge1 : 1 ≤ C₀' := le_max_right _ _
  induction q with
  | zero =>
    refine ⟨max (K₀ * C₀') 1, by positivity, ?_⟩
    intro Ω _ μ _ A dims hdims hbal hindep hiid _ hmom i P n
    let C₁ : ℝ := max (K₀ * C₀') 1
    have hn0_pos : 0 < n := Nat.cast_pos.mpr (hdims ⟨0, Nat.zero_lt_succ 1⟩)
    have hn1_ge : 1 ≤ dims ⟨1, Nat.lt_succ_self 1⟩ := hdims ⟨1, Nat.lt_succ_self 1⟩
    have hbal10 : (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ≤ C₀' * n :=
      (hbal ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_succ 1⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0_pos.le)
    let m2α : ℝ := ∫ ω', |A 0 0 0 ω'| ^ (2 * α) ∂μ
    have hm2α_nn : 0 ≤ m2α := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hrow_indep := iIndepFun_slice_row (d := dims ⟨1, Nat.lt_succ_self 1⟩) hindep 0 i.1
    have hbase := hK₀ hn1_ge (fun j ↦ A 0 i.1 j.1) hrow_indep
      (fun j ↦ (hiid 0 i.1 j.1).trans (hiid 0 i.1 0).symm)
      ((hiid 0 i.1 0).symm.memLp_snd (hmom 0))
    rw [identDistrib_integral_abs_rpow (hiid 0 i.1 0) (4 * α)] at hbase
    have hpt_le : ∀ ω,
        (max (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
            (|P ω i j| ^ (2 * α) -
              C₁ * n ^ (((1 + 0 - 1 : ℕ) : ℝ) * α) *
                ∏ r : Fin 1, ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ)) 0) ^ 2 ≤
          (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
            (|A 0 i.1 j.1 ω| ^ (2 * α) - ∫ ω', |A 0 i.1 j.1 ω'| ^ (2 * α) ∂μ)) ^ 2 := fun ω ↦ by
      have h1_le_C₁ : 1 ≤ C₁ := le_max_right _ _
      have hsum_le :
          ∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
              (|P ω i j| ^ (2 * α) -
                C₁ * n ^ (((1 + 0 - 1 : ℕ) : ℝ) * α) *
                  ∏ r : Fin 1, ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ) ≤
            ∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
              (|A 0 i.1 j.1 ω| ^ (2 * α) - ∫ ω', |A 0 i.1 j.1 ω'| ^ (2 * α) ∂μ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hPij : P ω i j = A 0 i.1 j.1 ω := by simp [P]
        have hm_eq : ∫ ω', |A 0 i.1 j.1 ω'| ^ (2 * α) ∂μ = m2α :=
          identDistrib_integral_abs_rpow (hiid 0 i.1 j.1) (2 * α)
        have hprod1 : (∏ r : Fin 1, ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ) = m2α :=
          Fin.prod_univ_one _
        have hzero0 : (((1 + 0 - 1 : ℕ) : ℝ) * α) = 0 := by norm_num
        rw [hPij, hm_eq, hprod1, hzero0, Real.rpow_zero, mul_one]
        nlinarith [hm2α_nn, h1_le_C₁]
      have hmax_le :
          max (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
              (|P ω i j| ^ (2 * α) -
                C₁ * n ^ (((1 + 0 - 1 : ℕ) : ℝ) * α) *
                  ∏ r : Fin 1, ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ)) 0 ≤
            |∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
              (|A 0 i.1 j.1 ω| ^ (2 * α) - ∫ ω', |A 0 i.1 j.1 ω'| ^ (2 * α) ∂μ)| :=
        max_le (hsum_le.trans (le_abs_self _)) (abs_nonneg _)
      calc (max (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
              (|P ω i j| ^ (2 * α) -
                C₁ * n ^ (((1 + 0 - 1 : ℕ) : ℝ) * α) *
                  ∏ r : Fin 1, ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ)) 0) ^ 2
          ≤ |∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
              (|A 0 i.1 j.1 ω| ^ (2 * α) - ∫ ω', |A 0 i.1 j.1 ω'| ^ (2 * α) ∂μ)| ^ 2 :=
            pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
        _ = (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
              (|A 0 i.1 j.1 ω| ^ (2 * α) - ∫ ω', |A 0 i.1 j.1 ω'| ^ (2 * α) ∂μ)) ^ 2 := sq_abs _
    have hRHS_int : Integrable (fun ω ↦
        (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
          (|A 0 i.1 j.1 ω| ^ (2 * α) - ∫ ω', |A 0 i.1 j.1 ω'| ^ (2 * α) ∂μ)) ^ 2) μ :=
      (memLp_finsetSum Finset.univ fun j _ ↦ by
        have h := (memLp_rpow_of_memLp_abs h2α0 h4α0
          ((hiid 0 i.1 j.1).symm.memLp_snd (hmom 0))).mono_exponent
          (ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ (4 * α) / (2 * α) by
            rw [le_div_iff₀ h2α0]; linarith))
        rw [show ENNReal.ofReal 2 = 2 by norm_num] at h
        exact h.sub (memLp_const _)).integrable_sq
    have hLHS_int : Integrable (fun ω ↦
        (max (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
            (|P ω i j| ^ (2 * α) -
              C₁ * n ^ (((1 + 0 - 1 : ℕ) : ℝ) * α) *
                ∏ r : Fin 1, ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ)) 0) ^ 2) μ := by
      have haesm : AEStronglyMeasurable (fun ω ↦
          (max (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
              (|P ω i j| ^ (2 * α) -
                C₁ * n ^ (((1 + 0 - 1 : ℕ) : ℝ) * α) *
                  ∏ r : Fin 1, ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ)) 0) ^ 2) μ := by
        have hP_ae : ∀ j, AEMeasurable (fun ω ↦ P ω i j) μ := fun j ↦ by
          have hP_eq : (fun ω ↦ P ω i j) = fun ω ↦ A 0 i.1 j.1 ω := by ext ω; simp [P]
          rw [hP_eq]
          exact ((hiid 0 i.1 j.1).symm.memLp_snd (hmom 0)).aemeasurable
        exact ((((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          ((measurable_abs_rpow (2 * α)).comp_aemeasurable (hP_ae j)).sub
            aemeasurable_const).max aemeasurable_const)).pow_const 2).aestronglyMeasurable
      exact hRHS_int.mono' haesm (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le ω)
    have hmono := integral_mono hLHS_int hRHS_int hpt_le
    have hM4_nn : 0 ≤ ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hprod_mom : (∏ r : Fin 1, ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ) =
        ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ := Fin.prod_univ_one _
    have hzero_nat : (((1 + 0 - 1 : ℕ) : ℝ)) = 0 := by norm_num
    rw [hprod_mom, hzero_nat]
    have hzero_mul : (0 : ℝ) * α = 0 := zero_mul α
    have h2α_zero : 2 * α * 0 + 1 = 1 := by ring
    rw [hzero_mul, h2α_zero, Real.rpow_one]
    calc ∫ ω, (max (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
            (|P ω i j| ^ (2 * α) -
              C₁ * n ^ (0 : ℝ) * ∏ r : Fin 1, ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ)) 0) ^ 2 ∂μ
        ≤ ∫ ω, (∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
            (|A 0 i.1 j.1 ω| ^ (2 * α) - ∫ ω', |A 0 i.1 j.1 ω'| ^ (2 * α) ∂μ)) ^ 2 ∂μ := by
            convert hmono using 3
            simp
      _ ≤ K₀ * (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) * ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ := hbase
      _ ≤ K₀ * (C₀' * n) * ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbal10 hK₀0) hM4_nn
      _ = (K₀ * C₀') * n * ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ := by ring
      _ ≤ C₁ * n * ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0_pos.le) hM4_nn
  | succ q ih =>
    obtain ⟨C', hC'0, hC'⟩ := ih (Nat.succ_pos q)
    obtain ⟨C_ent, hCent0, hCent⟩ :=
      exists_const_moment_randomMatrixProd_entry (p := q + 1) (Nat.succ_pos q) (α := 2 * α)
        (by linarith)
    let K_step : ℝ := K_ros * C₀' ^ α
    have hKstep_nn : 0 ≤ K_step := mul_nonneg hKros0 (Real.rpow_nonneg (by linarith) _)
    let C : ℝ := max (K_step * C')
      (2 * (K₂ * C_ent * C₀' ^ (2 * α * (q + 1) + 1) + (K_step * C₀') ^ 2 * C'))
    refine ⟨C, by positivity, ?_⟩
    intro Ω _ μ _ A dims hdims hbal hindep hiid hmean hmom i P n
    let p' : ℕ := q + 1
    let A' := prefixArray A
    let dims' := prefixDims dims
    let r_last : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
    let d : ℕ := dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
    let m_last : ℕ := dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
    have hd1 : 1 ≤ d := hdims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
    have hm_last1 : 1 ≤ m_last := hdims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
    have hn0_pos : 0 < n := Nat.cast_pos.mpr (hdims ⟨0, Nat.zero_lt_succ (p' + 1)⟩)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hm_last_pos : (0 : ℝ) < m_last := by exact_mod_cast hm_last1
    have hd_le_n : (d : ℝ) ≤ C₀' * n :=
      (hbal ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩ ⟨0, Nat.zero_lt_succ (p' + 1)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0_pos.le)
    have hm_le_n : (m_last : ℝ) ≤ C₀' * n :=
      (hbal ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩ ⟨0, Nat.zero_lt_succ (p' + 1)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0_pos.le)
    have hdims_le_n : ∀ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ) ≤ C₀' * n := fun r ↦
      (hbal ⟨r.1 + 1, by omega⟩ ⟨0, Nat.zero_lt_succ (p' + 1)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0_pos.le)
    have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ :=
      fun r a b ↦ ((hiid r a b).symm.memLp_snd (hmom r)).aemeasurable
    have hindep' := iIndepFun_init_of_succ hindep
    have hP'_ent : ∀ k : Fin d,
        MemLp (fun ω ↦ randomMatrixProd A' dims' ω i k) (ENNReal.ofReal (4 * α)) μ ∧
        ∫ ω, |randomMatrixProd A' dims' ω i k| ^ (4 * α) ∂μ ≤
          C_ent * (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (2 * α) *
            ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (4 * α) ∂μ := fun k ↦ by
      have h := hCent A' dims' hindep' (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _)
        (fun r ↦ by rw [show 2 * (2 * α) = 4 * α by ring]; exact hmom _) i k
      rw [show 2 * (2 * α) = 4 * α by ring, max_eq_left (by linarith : (1 : ℝ) ≤ 2 * α)] at h
      exact h
    let P' := randomMatrixProd A' dims'
    let B_mat := lastSliceMat A dims
    have hind_split := indepFun_randomMatrixProd_init_last dims hindep hA_ae
    have hP'_ae : AEMeasurable P' μ :=
      aemeasurable_randomMatrixProd (A := A') dims' fun r a b ↦ hA_ae _ a b
    have hB_ae := aemeasurable_matrix_of (m := d) (n := m_last) (hA_ae r_last)
    let M2α_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (2 * α) ∂μ
    let M4α_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (4 * α) ∂μ
    have hM2α_last_nn : 0 ≤ M2α_last :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hM4α_last_nn : 0 ≤ M4α_last :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hB_indep := iIndepFun_slice_uncurry (d := d) (m_last := m_last) hindep r_last
    have hB_mean : ∀ (k : Fin d) (l : Fin m_last), ∫ ω, A r_last k.1 l.1 ω ∂μ = 0 :=
      fun k l ↦ (hiid r_last k.1 l.1).integral_eq.trans (hmean r_last)
    let E_last : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩)) (Fin d) ℝ → ℝ :=
      fun M ↦ ∫ ω, |∑ k : Fin d, M i k * A r_last k.1 0 ω| ^ (2 * α) ∂μ
    have hE_last_le : ∀ M, E_last M ≤
        K_ros * (C₀' * n) ^ (α - 1) * M2α_last * ∑ k : Fin d, |M i k| ^ (2 * α) := fun M ↦ by
      have hcol_indep := iIndepFun_slice_col (d := d) hindep r_last 0
      have hcol_iid : ∀ k : Fin d,
          IdentDistrib (A r_last k.1 0) (A r_last (⟨0, hd1⟩ : Fin d).1 0) μ μ :=
        fun k ↦ (hiid r_last k.1 0).trans (hiid r_last 0 0).symm
      have h0_mean : ∫ ω, A r_last (⟨0, hd1⟩ : Fin d).1 0 ω ∂μ = 0 :=
        (hiid r_last 0 0).integral_eq.trans (hmean r_last)
      have h0_Lp : MemLp (A r_last (⟨0, hd1⟩ : Fin d).1 0) (ENNReal.ofReal (2 * α)) μ :=
        ((hiid r_last 0 0).symm.memLp_snd (hmom r_last)).mono_exponent h2α_le_4α
      have h0_mom : ∫ ω, |A r_last (⟨0, hd1⟩ : Fin d).1 0 ω| ^ (2 * α) ∂μ = M2α_last :=
        identDistrib_integral_abs_rpow (hiid r_last 0 0) (2 * α)
      obtain ⟨_, hstep⟩ := hKros hd1 (fun k ↦ M i k) (fun k ↦ A r_last k.1 0) hcol_indep
        hcol_iid h0_mean h0_Lp
      rw [h0_mom, max_eq_left hα] at hstep
      have hd_rpow : (d : ℝ) ^ (α - 1) ≤ (C₀' * n) ^ (α - 1) :=
        Real.rpow_le_rpow hd_pos.le hd_le_n (by linarith)
      have hsum_nn : 0 ≤ ∑ k : Fin d, |M i k| ^ (2 * α) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      calc E_last M
          ≤ K_ros * (d : ℝ) ^ (α - 1) * (∑ k : Fin d, |M i k| ^ (2 * α)) * M2α_last := hstep
        _ ≤ K_ros * (C₀' * n) ^ (α - 1) * (∑ k : Fin d, |M i k| ^ (2 * α)) * M2α_last := by
            gcongr
        _ = K_ros * (C₀' * n) ^ (α - 1) * M2α_last * ∑ k : Fin d, |M i k| ^ (2 * α) := by ring
    have hE_last_col : ∀ M (l : Fin m_last),
        ∫ ω, |∑ k : Fin d, M i k * A r_last k.1 l.1 ω| ^ (2 * α) ∂μ = E_last M := fun M l ↦ by
      have hind_l := iIndepFun_slice_col (d := d) hindep r_last l.1
      have hind_0 := iIndepFun_slice_col (d := d) hindep r_last 0
      have hpi_l : μ.map (fun ω u ↦ A r_last u.1 l.1 ω) =
          Measure.pi (fun u : Fin d ↦ μ.map (fun ω ↦ A r_last u.1 l.1 ω)) :=
        hind_l.map_fun_eq_pi_map fun u ↦ hA_ae r_last u.1 l.1
      have hpi_0 : μ.map (fun ω u ↦ A r_last u.1 0 ω) =
          Measure.pi (fun u : Fin d ↦ μ.map (fun ω ↦ A r_last u.1 0 ω)) :=
        hind_0.map_fun_eq_pi_map fun u ↦ hA_ae r_last u.1 0
      have hnu_eq : (fun u : Fin d ↦ μ.map (fun ω ↦ A r_last u.1 l.1 ω)) =
          fun u : Fin d ↦ μ.map (fun ω ↦ A r_last u.1 0 ω) :=
        funext fun u ↦ ((hiid r_last u.1 l.1).trans (hiid r_last u.1 0).symm).map_eq
      have hmeas_g : Measurable (fun x : Fin d → ℝ ↦ |∑ k : Fin d, M i k * x k| ^ (2 * α)) :=
        (measurable_abs_rpow (2 * α)).comp (Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_const.mul (measurable_pi_apply k))
      rw [show (∫ ω, |∑ k : Fin d, M i k * A r_last k.1 l.1 ω| ^ (2 * α) ∂μ) =
          ∫ x, |∑ k : Fin d, M i k * x k| ^ (2 * α) ∂(μ.map fun ω u ↦ A r_last u.1 l.1 ω) from
        (integral_map (AEMeasurable.of_eval fun u ↦ hA_ae r_last u.1 l.1)
          hmeas_g.aestronglyMeasurable).symm]
      rw [hpi_l, hnu_eq, ← hpi_0, integral_map
        (AEMeasurable.of_eval fun u ↦ hA_ae r_last u.1 0) hmeas_g.aestronglyMeasurable]
    let prodM2α' : ℝ := ∏ r : Fin p', ∫ ω', |A' r 0 0 ω'| ^ (2 * α) ∂μ
    let prodM4α' : ℝ := ∏ r : Fin p', ∫ ω', |A' r 0 0 ω'| ^ (4 * α) ∂μ
    let prodM2α : ℝ := ∏ r : Fin (p' + 1), ∫ ω', |A r 0 0 ω'| ^ (2 * α) ∂μ
    let prodM4α : ℝ := ∏ r : Fin (p' + 1), ∫ ω', |A r 0 0 ω'| ^ (4 * α) ∂μ
    have hprodM2α_eq : prodM2α = prodM2α' * M2α_last := by
      dsimp only [prodM2α, prodM2α', M2α_last]
      rw [Fin.prod_univ_castSucc]; rfl
    have hprodM4α_eq : prodM4α = prodM4α' * M4α_last := by
      dsimp only [prodM4α, prodM4α', M4α_last]
      rw [Fin.prod_univ_castSucc]; rfl
    have hM2α_sq_le : M2α_last ^ 2 ≤ M4α_last := by
      have h2α_int : Integrable (fun ω ↦ |A r_last 0 0 ω| ^ (2 * α)) μ :=
        integrable_abs_rpow_of_memLp h2α0 ((hmom r_last).mono_exponent h2α_le_4α)
      have h4α_int : Integrable (fun ω ↦ |A r_last 0 0 ω| ^ (4 * α)) μ :=
        integrable_abs_rpow_of_memLp h4α0 (hmom r_last)
      have hjen := rpow_integral_le_integral_rpow (p := 2) one_le_two
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) h2α_int
        (h4α_int.congr (ae_of_all _ fun ω ↦ by
          dsimp only; rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring))
      rw [← Real.rpow_two]
      refine hjen.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
      dsimp only; rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    let condShift : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩)) (Fin d) ℝ → ℝ :=
      fun M ↦ (m_last : ℝ) * (E_last M - K_step * C' * n ^ (α * (q + 1)) * prodM2α)
    let T₁ : Ω → ℝ := fun ω ↦ ∑ l : Fin m_last, (|P ω i l| ^ (2 * α) - E_last (P' ω))
    let T₂ : Ω → ℝ := fun ω ↦ condShift (P' ω)
    have hC_ge1 : K_step * C' ≤ C := le_max_left _ _
    have hC_ge2 : 2 * (K₂ * C_ent * C₀' ^ (2 * α * (q + 1) + 1) +
        (K_step * C₀') ^ 2 * C') ≤ C := le_max_right _ _
    have hpos_split : ∀ ω,
        max (∑ l : Fin m_last,
            (|P ω i l| ^ (2 * α) - C * n ^ (((p' + 1 - 1 : ℕ) : ℝ) * α) * prodM2α)) 0 ≤
          |T₁ ω| + max (T₂ ω) 0 := fun ω ↦ by
      have hP'ω_sum :
          (∑ l : Fin m_last,
              (|P ω i l| ^ (2 * α) - C * n ^ (((p' + 1 - 1 : ℕ) : ℝ) * α) * prodM2α)) ≤
            T₁ ω + T₂ ω := by
        have hce : (m_last : ℝ) * (K_step * C' * n ^ (α * (q + 1)) * prodM2α) ≤
            (m_last : ℝ) * (C * n ^ (((p' + 1 - 1 : ℕ) : ℝ) * α) * prodM2α) := by
          have hexp : (((p' + 1 - 1 : ℕ) : ℝ) * α) = α * (q + 1) := by
            simp only [p', Nat.add_sub_cancel]; push_cast; ring
          rw [hexp]
          have hnn : 0 ≤ (m_last : ℝ) * n ^ (α * (q + 1)) * prodM2α :=
            mul_nonneg (mul_nonneg hm_last_pos.le (Real.rpow_nonneg hn0_pos.le _))
              (Finset.prod_nonneg fun _ _ ↦
                integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          nlinarith
        dsimp only [T₁, T₂, condShift]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        linarith
      exact max_le (hP'ω_sum.trans (add_le_add (le_abs_self _) (le_max_left _ _)))
        (add_nonneg (abs_nonneg _) (le_max_right _ _))
    have hsq_split : ∀ ω,
        (max (∑ l : Fin m_last,
            (|P ω i l| ^ (2 * α) - C * n ^ (((p' + 1 - 1 : ℕ) : ℝ) * α) * prodM2α)) 0) ^ 2 ≤
          2 * (|T₁ ω| ^ 2 + (max (T₂ ω) 0) ^ 2) := fun ω ↦ by
      calc (max (∑ l : Fin m_last,
              (|P ω i l| ^ (2 * α) - C * n ^ (((p' + 1 - 1 : ℕ) : ℝ) * α) * prodM2α)) 0) ^ 2
          ≤ (|T₁ ω| + max (T₂ ω) 0) ^ 2 :=
            pow_le_pow_left₀ (le_max_right _ _) (hpos_split ω) 2
        _ ≤ 2 * (|T₁ ω| ^ 2 + (max (T₂ ω) 0) ^ 2) := by
            linarith [sq_nonneg (|T₁ ω| - max (T₂ ω) 0)]
    let F : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩)) (Fin d) ℝ →
        Matrix (Fin d) (Fin m_last) ℝ → ℝ := fun M b ↦
      (∑ l : Fin m_last, (|∑ k : Fin d, M i k * b k l| ^ (2 * α) - E_last M)) ^ 2
    have hE_last_meas : Measurable E_last := by
      let g : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩)) (Fin d) ℝ × (Fin d → ℝ) → ℝ :=
        fun p ↦ |∑ k : Fin d, p.1 i k * p.2 k| ^ (2 * α)
      have hg_meas : Measurable g :=
        (measurable_abs_rpow (2 * α)).comp (Finset.measurable_sum Finset.univ fun k _ ↦
          (measurable_fst.eval_matrix).mul ((measurable_pi_apply k).comp measurable_snd))
      have heq_map : E_last =
          fun M ↦ ∫ x : Fin d → ℝ, g (M, x) ∂(μ.map fun ω (k : Fin d) ↦ A r_last k.1 0 ω) := by
        ext M
        exact (integral_map (AEMeasurable.of_eval fun k ↦ hA_ae r_last k.1 0)
          ((hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).symm
      rw [heq_map]
      exact hg_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hF_meas : Measurable (Function.uncurry F) :=
      (Finset.measurable_sum Finset.univ fun l _ ↦
        ((measurable_abs_rpow (2 * α)).comp (Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_fst.eval_matrix.mul measurable_snd.eval_matrix)).sub
          (hE_last_meas.comp measurable_fst)).pow_const 2
    let G : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩)) (Fin d) ℝ → ℝ := fun M ↦
      K₂ * (d : ℝ) ^ (2 * α - 1) * (m_last : ℝ) * (∑ k : Fin d, |M i k| ^ (4 * α)) * M4α_last
    have hP'_4α_int : ∀ k : Fin d, Integrable (fun ω ↦ |P' ω i k| ^ (4 * α)) μ :=
      fun k ↦ integrable_abs_rpow_of_memLp h4α0 (hP'_ent k).1
    have hG_int : Integrable (fun ω ↦ G (P' ω)) μ :=
      ((integrable_finsetSum Finset.univ fun k _ ↦ hP'_4α_int k).const_mul _).mul_const M4α_last
    have hcond : ∀ M, Integrable (fun ω ↦ F M (B_mat ω)) μ ∧
        ∫ ω, F M (B_mat ω) ∂μ ≤ G M := fun M ↦ by
      let B_fin : Fin d → Fin m_last → Ω → ℝ := fun k l ω ↦ A r_last k.1 l.1 ω
      have hB_iid : ∀ k l, IdentDistrib (B_fin k l)
          (B_fin ⟨0, hd1⟩ ⟨0, hm_last1⟩) μ μ :=
        fun k l ↦ (hiid r_last k.1 l.1).trans (hiid r_last 0 0).symm
      have hB_00 : MemLp (B_fin ⟨0, hd1⟩ ⟨0, hm_last1⟩) (ENNReal.ofReal (4 * α)) μ :=
        (hiid r_last 0 0).symm.memLp_snd (hmom r_last)
      have hbound := cond_concentration_alpha_one_bound hα hd1 hm_last1 (fun k ↦ M i k) B_fin
        hB_indep hB_mean hB_iid hB_00 (fun a' B' h1 h2 h3 ↦ hK₂ a' B' h1 h2 h3)
        (E_last M) (hE_last_col M)
      have hX_Lp : MemLp (fun ω ↦ ∑ l : Fin m_last,
            (|∑ k : Fin d, M i k * B_fin k l ω| ^ (2 * α) - E_last M)) 2 μ :=
        memLp_finsetSum Finset.univ fun l _ ↦ by
          have hlin : MemLp (fun ω ↦ ∑ k : Fin d, M i k * B_fin k l ω)
              (ENNReal.ofReal (4 * α)) μ :=
            memLp_finsetSum Finset.univ fun k _ ↦
              ((hiid r_last k.1 l.1).symm.memLp_snd (hmom r_last)).const_mul (M i k)
          have hpow := (memLp_rpow_of_memLp_abs h2α0 h4α0 hlin).mono_exponent
            (ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ (4 * α) / (2 * α) by
              rw [le_div_iff₀ h2α0]; linarith))
          rw [show ENNReal.ofReal 2 = 2 by norm_num] at hpow
          exact hpow.sub (memLp_const _)
      refine ⟨hX_Lp.integrable_sq, ?_⟩
      refine hbound.trans_eq ?_
      have hm0 : ∫ ω, |B_fin ⟨0, hd1⟩ ⟨0, hm_last1⟩ ω| ^ (4 * α) ∂μ = M4α_last :=
        identDistrib_integral_abs_rpow (hiid r_last 0 0) (4 * α)
      rw [hm0]
    obtain ⟨hT₁_int, hT₁_le⟩ := indepFun_integral_le_of_cond hind_split hP'_ae hB_ae hF_meas
      (fun _ _ ↦ sq_nonneg _) hG_int (fun M ↦ (hcond M).1) (fun M ↦ (hcond M).2)
    have hT₁_eq : (fun ω ↦ |T₁ ω| ^ 2) = fun ω ↦ F (P' ω) (B_mat ω) := by
      ext ω; dsimp only [T₁, F, P, P', B_mat]; rw [sq_abs, randomMatrixProd_succ]
      simp only [Matrix.mul_apply]; rfl
    have hT₁_int' : Integrable (fun ω ↦ |T₁ ω| ^ 2) μ := hT₁_eq ▸ hT₁_int
    have hT₁_bound : ∫ ω, |T₁ ω| ^ 2 ∂μ ≤
        K₂ * C_ent * C₀' ^ (2 * α * (q + 1) + 1) * n ^ (2 * α * (q + 1) + 1) * prodM4α := by
      have hG_eval : ∫ ω, G (P' ω) ∂μ =
          K₂ * (d : ℝ) ^ (2 * α - 1) * (m_last : ℝ) *
            (∑ k : Fin d, ∫ ω, |P' ω i k| ^ (4 * α) ∂μ) * M4α_last := by
        dsimp only [G]
        rw [integral_mul_const, integral_const_mul, integral_finsetSum Finset.univ
          fun k _ ↦ hP'_4α_int k]
      set B_ent : ℝ := C_ent * (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (2 * α) *
        prodM4α'
      have hsum_ent : ∑ k : Fin d, ∫ ω, |P' ω i k| ^ (4 * α) ∂μ ≤ (d : ℝ) * B_ent := by
        calc ∑ k : Fin d, ∫ ω, |P' ω i k| ^ (4 * α) ∂μ
            ≤ (Finset.univ : Finset (Fin d)).card • B_ent :=
              Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ ↦ (hP'_ent k).2
          _ = (d : ℝ) * B_ent := by simp
      have hd_pow : (d : ℝ) ^ (2 * α - 1) * (d : ℝ) = (d : ℝ) ^ (2 * α) := by
        rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
      have hprod_dims_le : (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ≤ (C₀' * n) ^ q := by
        calc ∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)
            ≤ ∏ _r : Fin q, (C₀' * n) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun r _ ↦ hdims_le_n r)
          _ = (C₀' * n) ^ q := by simp
      have hprod_rpow_le : (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (2 * α) ≤
          (C₀' * n) ^ (2 * α * q) := by
        have h1 := Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          hprod_dims_le (by linarith : 0 ≤ 2 * α)
        refine h1.trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hd_rpow_le : (d : ℝ) ^ (2 * α) ≤ (C₀' * n) ^ (2 * α) :=
        Real.rpow_le_rpow hd_pos.le hd_le_n (by linarith)
      have hcomb : (C₀' * n) ^ (2 * α * q) * (C₀' * n) ^ (2 * α) * (C₀' * n) =
          C₀' ^ (2 * α * (q + 1) + 1) * n ^ (2 * α * (q + 1) + 1) := by
        have hCn_pos : 0 < C₀' * n := mul_pos (by linarith) hn0_pos
        rw [← Real.rpow_add hCn_pos]
        have h1 : (C₀' * n) ^ (2 * α * q + 2 * α) * (C₀' * n) =
            (C₀' * n) ^ (2 * α * q + 2 * α + 1) := by
          rw [← Real.rpow_add_one hCn_pos.ne']
        rw [h1, Real.mul_rpow (by linarith) hn0_pos.le]
        congr 2 <;> ring
      calc ∫ ω, |T₁ ω| ^ 2 ∂μ
          ≤ ∫ ω, G (P' ω) ∂μ := hT₁_eq ▸ hT₁_le
        _ = K₂ * (d : ℝ) ^ (2 * α - 1) * (m_last : ℝ) *
              (∑ k : Fin d, ∫ ω, |P' ω i k| ^ (4 * α) ∂μ) * M4α_last := hG_eval
        _ ≤ K₂ * (d : ℝ) ^ (2 * α - 1) * (m_last : ℝ) * ((d : ℝ) * B_ent) * M4α_last :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_ent (by positivity)) hM4α_last_nn
        _ = K₂ * C_ent *
              ((∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (2 * α) *
                ((d : ℝ) ^ (2 * α - 1) * (d : ℝ)) * (m_last : ℝ)) *
              (prodM4α' * M4α_last) := by
            dsimp only [B_ent]; ring
        _ ≤ K₂ * C_ent * ((C₀' * n) ^ (2 * α * q) * (C₀' * n) ^ (2 * α) * (C₀' * n)) *
              prodM4α := by
            rw [hd_pow, hprodM4α_eq]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
              (mul_nonneg hK₂0 hCent0)) (mul_nonneg
              (Finset.prod_nonneg fun _ _ ↦
                integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hM4α_last_nn)
            exact mul_le_mul (mul_le_mul hprod_rpow_le hd_rpow_le
              (Real.rpow_nonneg hd_pos.le _) (by positivity))
              hm_le_n hm_last_pos.le (by positivity)
        _ = K₂ * C_ent * C₀' ^ (2 * α * (q + 1) + 1) * n ^ (2 * α * (q + 1) + 1) *
              prodM4α := by
            rw [hcomb]; ring
    have hih_row := hC' A' dims' (fun s ↦ hdims _)
      (fun q₁ q₂ ↦ hbal ⟨q₁.1, Nat.lt_succ_of_lt q₁.2⟩ ⟨q₂.1, Nat.lt_succ_of_lt q₂.2⟩)
      hindep' (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom _) i
    let posPartIH : Ω → ℝ := fun ω ↦
      max (∑ k : Fin d, (|P' ω i k| ^ (2 * α) -
        C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α')) 0
    have hT₂_le_IH : ∀ ω, max (T₂ ω) 0 ≤
        K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ) * M2α_last * posPartIH ω := fun ω ↦ by
      have hstep1 := hE_last_le (P' ω)
      have hconst_le : (d : ℝ) * (C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α') *
            (K_ros * (C₀' * n) ^ (α - 1) * M2α_last) ≤
          K_step * C' * n ^ (α * (q + 1)) * prodM2α := by
        have hC₀_exp : (C₀' * n) ^ (α - 1) * (C₀' * n) = C₀' ^ α * n ^ α := by
          have hCn_pos : 0 < C₀' * n := mul_pos (by linarith) hn0_pos
          rw [← Real.rpow_add_one hCn_pos.ne', sub_add_cancel,
            Real.mul_rpow (by linarith) hn0_pos.le]
        have hn_exp : n ^ α * n ^ (((p' - 1 : ℕ) : ℝ) * α) = n ^ (α * (q + 1)) := by
          rw [← Real.rpow_add hn0_pos]
          congr 1; simp only [p', Nat.add_sub_cancel]; ring
        have h1 : (d : ℝ) * (K_ros * (C₀' * n) ^ (α - 1) * M2α_last) ≤
            (C₀' * n) * (K_ros * (C₀' * n) ^ (α - 1) * M2α_last) :=
          mul_le_mul_of_nonneg_right hd_le_n
            (mul_nonneg (mul_nonneg hKros0 (Real.rpow_nonneg (by positivity) _)) hM2α_last_nn)
        have h2 : (C₀' * n) * (K_ros * (C₀' * n) ^ (α - 1) * M2α_last) *
              (C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α') =
            K_step * C' * n ^ (α * (q + 1)) * prodM2α := by
          calc (C₀' * n) * (K_ros * (C₀' * n) ^ (α - 1) * M2α_last) *
                  (C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α')
              = K_ros * ((C₀' * n) ^ (α - 1) * (C₀' * n)) * C' *
                  n ^ (((p' - 1 : ℕ) : ℝ) * α) * (prodM2α' * M2α_last) := by ring
            _ = (K_ros * C₀' ^ α) * C' * (n ^ α * n ^ (((p' - 1 : ℕ) : ℝ) * α)) * prodM2α := by
                rw [hC₀_exp, hprodM2α_eq]; ring
            _ = K_step * C' * n ^ (α * (q + 1)) * prodM2α := by rw [hn_exp]
        calc (d : ℝ) * (C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α') *
                (K_ros * (C₀' * n) ^ (α - 1) * M2α_last)
            = (d : ℝ) * (K_ros * (C₀' * n) ^ (α - 1) * M2α_last) *
                (C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α') := by ring
          _ ≤ (C₀' * n) * (K_ros * (C₀' * n) ^ (α - 1) * M2α_last) *
                (C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α') :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = K_step * C' * n ^ (α * (q + 1)) * prodM2α := h2
      have hT₂_le : T₂ ω ≤
          K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ) * M2α_last *
            ∑ k : Fin d, (|P' ω i k| ^ (2 * α) - C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α') := by
        dsimp only [T₂, condShift]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        have hstep1' := mul_le_mul_of_nonneg_left hstep1 hm_last_pos.le
        have hconst_le' := mul_le_mul_of_nonneg_left hconst_le hm_last_pos.le
        linarith
      exact max_le (hT₂_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
        (by positivity)
    have hIH_int : Integrable (fun ω ↦ (posPartIH ω) ^ 2) μ := by
      have haesm : AEStronglyMeasurable (fun ω ↦ (posPartIH ω) ^ 2) μ := by
        have hP'_ae_k : ∀ k : Fin d, AEMeasurable (fun ω ↦ P' ω i k) μ :=
          fun k ↦ aemeasurable_randomMatrixProd_apply dims' (fun r a b ↦ hA_ae _ a b) i k
        exact (((Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
          ((measurable_abs_rpow (2 * α)).comp_aemeasurable (hP'_ae_k k)).sub
            aemeasurable_const).max aemeasurable_const).pow_const 2).aestronglyMeasurable
      have hsum_Lp : MemLp (fun ω ↦ ∑ k : Fin d,
            (|P' ω i k| ^ (2 * α) - C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α')) 2 μ :=
        memLp_finsetSum Finset.univ fun k _ ↦ by
          have h := (memLp_rpow_of_memLp_abs h2α0 h4α0 (hP'_ent k).1).mono_exponent
            (ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ (4 * α) / (2 * α) by
              rw [le_div_iff₀ h2α0]; linarith))
          rw [show ENNReal.ofReal 2 = 2 by norm_num] at h
          exact h.sub (memLp_const _)
      exact hsum_Lp.integrable_sq.mono' haesm (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : posPartIH ω ≤
            |∑ k : Fin d, (|P' ω i k| ^ (2 * α) -
              C' * n ^ (((p' - 1 : ℕ) : ℝ) * α) * prodM2α')| :=
          max_le (le_abs_self _) (abs_nonneg _)
        exact (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans_eq (sq_abs _))
    have hT₂_int : Integrable (fun ω ↦ (max (T₂ ω) 0) ^ 2) μ := by
      have haesm : AEStronglyMeasurable (fun ω ↦ (max (T₂ ω) 0) ^ 2) μ :=
        ((((hE_last_meas.sub measurable_const).const_mul (m_last : ℝ)).comp_aemeasurable
          hP'_ae |>.max aemeasurable_const).pow_const 2).aestronglyMeasurable
      exact (hIH_int.const_mul
          ((K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ) * M2α_last) ^ 2)).mono' haesm
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
          exact pow_le_pow_left₀ (le_max_right _ _) (hT₂_le_IH ω) 2)
    have hT₂_bound : ∫ ω, (max (T₂ ω) 0) ^ 2 ∂μ ≤
        (K_step * C₀') ^ 2 * C' * n ^ (2 * α * (q + 1) + 1) * prodM4α := by
      have hscale_le : (K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ) * M2α_last) ^ 2 ≤
          (K_step * C₀') ^ 2 * n ^ (2 * α) * M4α_last := by
        have h1 : K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ) ≤ K_step * C₀' * n ^ α := by
          calc K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ)
              ≤ K_ros * (C₀' * n) ^ (α - 1) * (C₀' * n) :=
                mul_le_mul_of_nonneg_left hm_le_n
                  (mul_nonneg hKros0 (Real.rpow_nonneg (by positivity) _))
            _ = K_ros * ((C₀' * n) ^ (α - 1) * (C₀' * n)) := by ring
            _ = K_ros * (C₀' ^ α * n ^ α) := by
                have hCn_pos : 0 < C₀' * n := mul_pos (by linarith) hn0_pos
                rw [← Real.rpow_add_one hCn_pos.ne', sub_add_cancel,
                  Real.mul_rpow (by linarith) hn0_pos.le]
            _ = K_step * n ^ α := by dsimp only [K_step]; ring
            _ ≤ K_step * C₀' * n ^ α := by
                have hnn : 0 ≤ K_step * n ^ α :=
                  mul_nonneg hKstep_nn (Real.rpow_nonneg hn0_pos.le _)
                calc K_step * n ^ α = K_step * 1 * n ^ α := by ring
                  _ ≤ K_step * C₀' * n ^ α := by gcongr
        have h2 : (K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ)) ^ 2 ≤
            (K_step * C₀' * n ^ α) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have hn2α : (n ^ α) ^ 2 = n ^ (2 * α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0_pos.le]; push_cast; ring_nf
        calc (K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ) * M2α_last) ^ 2
            = (K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ)) ^ 2 * M2α_last ^ 2 := by ring
          _ ≤ (K_step * C₀' * n ^ α) ^ 2 * M4α_last :=
              mul_le_mul h2 hM2α_sq_le (sq_nonneg _) (by positivity)
          _ = (K_step * C₀') ^ 2 * n ^ (2 * α) * M4α_last := by
              rw [mul_pow, hn2α]
      have hmono := integral_mono hT₂_int
        (hIH_int.const_mul ((K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ) * M2α_last) ^ 2))
        fun ω ↦ by
          dsimp only; rw [← mul_pow]; exact pow_le_pow_left₀ (le_max_right _ _) (hT₂_le_IH ω) 2
      rw [integral_const_mul] at hmono
      have hn_exp : n ^ (2 * α) * n ^ (2 * α * ((p' - 1 : ℕ) : ℝ) + 1) =
          n ^ (2 * α * (q + 1) + 1) := by
        rw [← Real.rpow_add hn0_pos, show (p' - 1 : ℕ) = q from rfl]
        ring_nf
      calc ∫ ω, (max (T₂ ω) 0) ^ 2 ∂μ
          ≤ (K_ros * (C₀' * n) ^ (α - 1) * (m_last : ℝ) * M2α_last) ^ 2 *
              ∫ ω, (posPartIH ω) ^ 2 ∂μ := hmono
        _ ≤ ((K_step * C₀') ^ 2 * n ^ (2 * α) * M4α_last) *
              (C' * n ^ (2 * α * ((p' - 1 : ℕ) : ℝ) + 1) * prodM4α') :=
            mul_le_mul hscale_le hih_row (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = (K_step * C₀') ^ 2 * C' *
              (n ^ (2 * α) * n ^ (2 * α * ((p' - 1 : ℕ) : ℝ) + 1)) * (prodM4α' * M4α_last) := by
            ring
        _ = (K_step * C₀') ^ 2 * C' * n ^ (2 * α * (q + 1) + 1) * prodM4α := by
            rw [hn_exp, hprodM4α_eq]
    have hLHS_int : Integrable (fun ω ↦
        (max (∑ l : Fin m_last,
            (|P ω i l| ^ (2 * α) - C * n ^ (((p' + 1 - 1 : ℕ) : ℝ) * α) * prodM2α)) 0) ^ 2) μ := by
      have haesm : AEStronglyMeasurable (fun ω ↦
          (max (∑ l : Fin m_last,
              (|P ω i l| ^ (2 * α) -
                C * n ^ (((p' + 1 - 1 : ℕ) : ℝ) * α) * prodM2α)) 0) ^ 2) μ := by
        have hP_ae_l : ∀ l : Fin m_last, AEMeasurable (fun ω ↦ P ω i l) μ :=
          fun l ↦ aemeasurable_randomMatrixProd_apply dims hA_ae i l
        exact (((Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦
          ((measurable_abs_rpow (2 * α)).comp_aemeasurable (hP_ae_l l)).sub
            aemeasurable_const).max aemeasurable_const).pow_const 2).aestronglyMeasurable
      exact ((hT₁_int'.add hT₂_int).const_mul 2).mono' haesm (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_split ω)
    have hM : ∫ ω, (max (∑ l : Fin m_last,
            (|P ω i l| ^ (2 * α) - C * n ^ (((p' + 1 - 1 : ℕ) : ℝ) * α) * prodM2α)) 0) ^ 2 ∂μ ≤
        2 * (∫ ω, |T₁ ω| ^ 2 ∂μ + ∫ ω, (max (T₂ ω) 0) ^ 2 ∂μ) := by
      have h1 := integral_mono hLHS_int ((hT₁_int'.add hT₂_int).const_mul 2) hsq_split
      rw [integral_const_mul] at h1
      change _ ≤ 2 * ∫ a, (|T₁ a| ^ 2 + (max (T₂ a) 0) ^ 2) ∂μ at h1
      rwa [integral_add hT₁_int' hT₂_int] at h1
    have hexp_rhs : 2 * α * (((p' + 1 - 1 : ℕ) : ℝ)) + 1 = 2 * α * (q + 1) + 1 := by
      simp only [p', Nat.add_sub_cancel]; push_cast; ring
    rw [hexp_rhs]
    have hprodM4α_nn : 0 ≤ prodM4α :=
      Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc ∫ ω, (max (∑ l : Fin m_last,
            (|P ω i l| ^ (2 * α) - C * n ^ (((p' + 1 - 1 : ℕ) : ℝ) * α) * prodM2α)) 0) ^ 2 ∂μ
        ≤ 2 * (∫ ω, |T₁ ω| ^ 2 ∂μ + ∫ ω, (max (T₂ ω) 0) ^ 2 ∂μ) := hM
      _ ≤ 2 * (K₂ * C_ent * C₀' ^ (2 * α * (q + 1) + 1) * n ^ (2 * α * (q + 1) + 1) * prodM4α +
            (K_step * C₀') ^ 2 * C' * n ^ (2 * α * (q + 1) + 1) * prodM4α) :=
          mul_le_mul_of_nonneg_left (add_le_add hT₁_bound hT₂_bound) zero_le_two
      _ = (2 * (K₂ * C_ent * C₀' ^ (2 * α * (q + 1) + 1) + (K_step * C₀') ^ 2 * C')) *
            n ^ (2 * α * (q + 1) + 1) * prodM4α := by ring
      _ ≤ C * n ^ (2 * α * (q + 1) + 1) * prodM4α :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge2 (Real.rpow_nonneg hn0_pos.le _)) hprodM4α_nn

end PosPartFluctuation


end Papers.arxiv_2502_06711
