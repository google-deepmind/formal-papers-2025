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

/-!
# Column and Row Sum Moment and Concentration Bounds for Random Matrix Products

This module establishes the $L^{2\alpha}$ integrability and moment bounds for column sums and row
sums (`\label{l.concentr.1A1.1}`) and the $\alpha$-moment concentration bounds for sums of squared
column sums and
sums of squared row sums (`\label{l.concentr.1A1.2}`) of `randomMatrixProd`.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `memLp_colSum_randomMatrixProd`,
  `exists_const_colSum_rpow_randomMatrixProd`,
  `exists_const_rowSum_rpow_randomMatrixProd`: $L^{2\alpha}$ integrability and
  moment bounds for column sums and row sums of `randomMatrixProd` ($\alpha \ge 1$).
* `exists_const_colSum_sq_concentration_randomMatrixProd`,
  `exists_const_rowSum_sq_concentration_randomMatrixProd`: $\alpha$-moment
  concentration ($\alpha \in [1, 2]$) for sums of squared column sums and sums of squared row sums
  of `randomMatrixProd` with unit-variance entries.

## Source correspondence

Formalizes Section 4 (`\label{l.concentr.1A1.1}` and `\label{l.concentr.1A1.2}`) of
Jean-Christophe Mourrat, *Operator
$\ell^\infty \to \ell^\infty$ norm of products of random matrices with iid entries*
(`arXiv:2502.06711`), `matrix_norms.tex`:

* `\label{l.concentr.1A1.1}` (lines 1161--1184, 1684):
  `memLp_colSum_randomMatrixProd`,
  `exists_const_colSum_rpow_randomMatrixProd`,
  `exists_const_rowSum_rpow_randomMatrixProd`.
* `\label{l.concentr.1A1.2}` (lines 1186--1218, 1680):
  `exists_const_colSum_sq_concentration_randomMatrixProd`,
  `exists_const_rowSum_sq_concentration_randomMatrixProd`.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2502_06711

/-! ### 1. Column and Row Sum Moment and Quadratic Concentration Bounds  -/

section ColRowConcentration

/-- $L^{2\alpha}$ integrability for column sums of `randomMatrixProd`. -/
theorem memLp_colSum_randomMatrixProd
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : (1 : ℝ) / 2 ≤ α)
    (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ)
    (j : Fin (dims ⟨p, Nat.lt_succ_self p⟩)) :
    MemLp (fun ω ↦ ∑ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩),
      randomMatrixProd A dims ω i j) (ENNReal.ofReal (2 * α)) μ := by
  obtain ⟨_, _, hmom_entry⟩ := exists_const_moment_randomMatrixProd_entry hp hα
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (hmom_entry A dims hindep hiid hmean hmom i j).1

/-- Moment upper bound of order $2\alpha$ ($\alpha \ge 1$) for column sums of
`randomMatrixProd` of `p ≥ 1` independent matrices with i.i.d. centered entries
in $L^{2\alpha}$. -/
theorem exists_const_colSum_rpow_randomMatrixProd
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ),
        (∀ q, 1 ≤ dims q) →
        iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ →
        (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) →
        (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) →
        (∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) →
        ∀ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩),
          let P := randomMatrixProd A dims
          ∫ ω, |∑ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩), P ω i j| ^ (2 * α) ∂μ ≤
            C * (∏ r : Fin p, (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α *
              ∏ r : Fin p, ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨K, hK0, hK⟩ := single_step_linear_rpow_le (α := α) (by linarith)
  have h2α0 : 0 < 2 * α := by linarith
  have h2le_2α : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * α) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  induction q with
  | zero =>
    refine ⟨K, hK0, ?_⟩
    intro Ω _ μ _ A dims hdims hindep hiid hmean hmom j P
    have hn0 : 1 ≤ dims ⟨0, Nat.zero_lt_succ 1⟩ := hdims ⟨0, Nat.zero_lt_succ 1⟩
    have hn0_pos : (0 : ℝ) < dims ⟨0, Nat.zero_lt_succ 1⟩ := by exact_mod_cast hn0
    have hcol_indep := iIndepFun_slice_col (d := dims ⟨0, Nat.zero_lt_succ 1⟩) hindep 0 j.1
    have hcol_iid : ∀ i : Fin (dims ⟨0, Nat.zero_lt_succ 1⟩),
        IdentDistrib (A 0 i.1 j.1) (A 0 (⟨0, hn0⟩ : Fin (dims ⟨0, Nat.zero_lt_succ 1⟩)).1 j.1)
          μ μ :=
      fun i ↦ (hiid 0 i.1 j.1).trans (hiid 0 0 j.1).symm
    have h0_mean : ∫ ω, A 0 (⟨0, hn0⟩ : Fin (dims ⟨0, Nat.zero_lt_succ 1⟩)).1 j.1 ω ∂μ = 0 :=
      (hiid 0 0 j.1).integral_eq.trans (hmean 0)
    have h0_Lp : MemLp (A 0 (⟨0, hn0⟩ : Fin (dims ⟨0, Nat.zero_lt_succ 1⟩)).1 j.1)
        (ENNReal.ofReal (2 * α)) μ := (hiid 0 0 j.1).symm.memLp_snd (hmom 0)
    obtain ⟨_, hstep⟩ := hK hn0 (fun _ ↦ 1) (fun i ↦ A 0 i.1 j.1) hcol_indep hcol_iid h0_mean h0_Lp
    have h0_mom : ∫ ω, |A 0 (⟨0, hn0⟩ : Fin (dims ⟨0, Nat.zero_lt_succ 1⟩)).1 j.1 ω| ^
          (2 * α) ∂μ = ∫ ω, |A 0 0 0 ω| ^ (2 * α) ∂μ :=
      identDistrib_integral_abs_rpow (hiid 0 0 j.1) (2 * α)
    have hsum1 : (∑ _i : Fin (dims ⟨0, Nat.zero_lt_succ 1⟩), |(1 : ℝ)| ^ (2 * α)) =
        (dims ⟨0, Nat.zero_lt_succ 1⟩ : ℝ) := by simp
    have hpow : (dims ⟨0, Nat.zero_lt_succ 1⟩ : ℝ) ^ (α - 1) *
          (dims ⟨0, Nat.zero_lt_succ 1⟩ : ℝ) = (dims ⟨0, Nat.zero_lt_succ 1⟩ : ℝ) ^ α := by
      rw [← Real.rpow_add_one hn0_pos.ne', sub_add_cancel]
    have hP_eq : (fun ω ↦ |∑ i : Fin (dims ⟨0, Nat.zero_lt_succ 1⟩), P ω i j| ^ (2 * α)) =
        fun ω ↦ |∑ i : Fin (dims ⟨0, Nat.zero_lt_succ 1⟩), 1 * A 0 i.1 j.1 ω| ^ (2 * α) := by
      ext ω; simp [P]
    rw [hP_eq, Fin.prod_univ_one, Fin.prod_univ_one]
    refine hstep.trans_eq ?_
    rw [max_eq_left hα, hsum1, h0_mom, mul_assoc K, hpow]
    rfl
  | succ q ih =>
    obtain ⟨C', hC'0, hC'⟩ := ih (Nat.succ_pos q)
    refine ⟨K * C', mul_nonneg hK0 hC'0, ?_⟩
    intro Ω _ μ _ A dims hdims hindep hiid hmean hmom j P
    let p' : ℕ := q + 1
    let A' := prefixArray A
    let dims' := prefixDims dims
    let r_last : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
    let d : ℕ := dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
    let m₀ : ℕ := dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩
    have hd1 : 1 ≤ d := hdims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ :=
      fun r a b ↦ ((hiid r a b).symm.memLp_snd (hmom r)).aemeasurable
    have hindep' := iIndepFun_init_of_succ hindep
    have hcol_ih : ∀ k : Fin d,
        MemLp (fun ω ↦ ∑ i : Fin m₀, randomMatrixProd A' dims' ω i k) (ENNReal.ofReal (2 * α)) μ ∧
        ∫ ω, |∑ i : Fin m₀, randomMatrixProd A' dims' ω i k| ^ (2 * α) ∂μ ≤
          C' * (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α *
            ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ := fun k ↦
      ⟨memLp_colSum_randomMatrixProd (Nat.succ_pos q) (by linarith) A' dims' hindep'
          (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom _) k,
        hC' A' dims' (fun s ↦ hdims _) hindep' (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _)
          (fun r ↦ hmom _) k⟩
    let P' := randomMatrixProd A' dims'
    let B_mat := lastSliceMat A dims
    have hind_split := indepFun_randomMatrixProd_init_last dims hindep hA_ae
    have hP'_ae : AEMeasurable P' μ :=
      aemeasurable_randomMatrixProd (A := A') dims' fun r a b ↦ hA_ae _ a b
    have hB_ae := aemeasurable_matrix_of (m := d)
      (n := dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩) (hA_ae r_last)
    let M_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (2 * α) ∂μ
    have hM_last_nn : 0 ≤ M_last := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    let F : Matrix (Fin m₀) (Fin d) ℝ →
        Matrix (Fin d) (Fin (dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩)) ℝ → ℝ :=
      fun M b ↦ |∑ k : Fin d, (∑ i : Fin m₀, M i k) * b k j| ^ (2 * α)
    have hF_meas : Measurable (Function.uncurry F) :=
      (measurable_abs_rpow (2 * α)).comp (Finset.measurable_sum Finset.univ fun k _ ↦
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_fst.eval_matrix).mul measurable_snd.eval_matrix)
    let G : Matrix (Fin m₀) (Fin d) ℝ → ℝ := fun M ↦
      K * (d : ℝ) ^ (α - 1) * (∑ k : Fin d, |∑ i : Fin m₀, M i k| ^ (2 * α)) * M_last
    have hcol_int : ∀ k : Fin d, Integrable (fun ω ↦ |∑ i : Fin m₀, P' ω i k| ^ (2 * α)) μ :=
      fun k ↦ integrable_abs_rpow_of_memLp h2α0 (hcol_ih k).1
    have hG_int : Integrable (fun ω ↦ G (P' ω)) μ :=
      ((integrable_finsetSum Finset.univ fun k _ ↦ hcol_int k).const_mul _).mul_const M_last
    have hB_col_indep := iIndepFun_slice_col (d := d) hindep r_last j.1
    have hB_col_iid : ∀ k : Fin d, IdentDistrib (A r_last k.1 j.1)
        (A r_last (⟨0, hd1⟩ : Fin d).1 j.1) μ μ :=
      fun k ↦ (hiid r_last k.1 j.1).trans (hiid r_last 0 j.1).symm
    have hB0_mean : ∫ ω, A r_last (⟨0, hd1⟩ : Fin d).1 j.1 ω ∂μ = 0 :=
      (hiid r_last 0 j.1).integral_eq.trans (hmean r_last)
    have hB0_Lp : MemLp (A r_last (⟨0, hd1⟩ : Fin d).1 j.1) (ENNReal.ofReal (2 * α)) μ :=
      (hiid r_last 0 j.1).symm.memLp_snd (hmom r_last)
    have hB0_mom : ∫ ω, |A r_last (⟨0, hd1⟩ : Fin d).1 j.1 ω| ^ (2 * α) ∂μ = M_last :=
      identDistrib_integral_abs_rpow (hiid r_last 0 j.1) (2 * α)
    have hcond : ∀ M, Integrable (fun ω ↦ F M (B_mat ω)) μ ∧
        ∫ ω, F M (B_mat ω) ∂μ ≤ G M := fun M ↦ by
      obtain ⟨hint, hle⟩ := hK hd1 (fun k ↦ ∑ i : Fin m₀, M i k) (fun k ↦ A r_last k.1 j.1)
        hB_col_indep hB_col_iid hB0_mean hB0_Lp
      rw [hB0_mom, max_eq_left hα] at hle
      exact ⟨hint, hle⟩
    obtain ⟨_, hFG_le⟩ := indepFun_integral_le_of_cond hind_split hP'_ae hB_ae hF_meas
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hG_int
      (fun M ↦ (hcond M).1) (fun M ↦ (hcond M).2)
    have hP_eq : (fun ω ↦ |∑ i : Fin m₀, P ω i j| ^ (2 * α)) = fun ω ↦ F (P' ω) (B_mat ω) := by
      ext ω
      dsimp only [P, F, P', B_mat]
      rw [randomMatrixProd_succ]
      simp_rw [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_comm]
      exact congrArg (|·| ^ (2 * α)) (Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm)
    have hG_eval : ∫ ω, G (P' ω) ∂μ =
        K * (d : ℝ) ^ (α - 1) * (∑ k : Fin d, ∫ ω, |∑ i : Fin m₀, P' ω i k| ^ (2 * α) ∂μ) *
          M_last := by
      dsimp only [G]
      rw [integral_mul_const, integral_const_mul, integral_finsetSum Finset.univ
        fun k _ ↦ hcol_int k]
    set B_ih : ℝ := C' * (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α *
      ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ
    have hsum_ih : ∑ k : Fin d, ∫ ω, |∑ i : Fin m₀, P' ω i k| ^ (2 * α) ∂μ ≤ (d : ℝ) * B_ih := by
      calc ∑ k : Fin d, ∫ ω, |∑ i : Fin m₀, P' ω i k| ^ (2 * α) ∂μ
          ≤ (Finset.univ : Finset (Fin d)).card • B_ih :=
            Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ ↦ (hcol_ih k).2
        _ = (d : ℝ) * B_ih := by simp
    have hd_pow : (d : ℝ) ^ (α - 1) * (d : ℝ) = (d : ℝ) ^ α := by
      rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
    have hprod_dims : (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α *
          (d : ℝ) ^ α =
        (∏ r : Fin (p' + 1), (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α := by
      rw [← Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hd_pos.le]
      congr 1; symm; rw [Fin.prod_univ_castSucc]; rfl
    have hprod_mom : (∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ) * M_last =
        ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ := by
      symm; rw [Fin.prod_univ_castSucc]; rfl
    calc ∫ ω, |∑ i : Fin m₀, P ω i j| ^ (2 * α) ∂μ
        ≤ ∫ ω, G (P' ω) ∂μ := hP_eq ▸ hFG_le
      _ = K * (d : ℝ) ^ (α - 1) * (∑ k : Fin d, ∫ ω, |∑ i : Fin m₀, P' ω i k| ^ (2 * α) ∂μ) *
            M_last := hG_eval
      _ ≤ K * (d : ℝ) ^ (α - 1) * ((d : ℝ) * B_ih) * M_last :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_ih (by positivity)) hM_last_nn
      _ = (K * C') *
            ((∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α *
              ((d : ℝ) ^ (α - 1) * (d : ℝ))) *
            ((∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ) * M_last) := by
          dsimp only [B_ih]; ring
      _ = K * C' * (∏ r : Fin (p' + 1), (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α *
            ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ := by
          rw [hd_pow, hprod_dims, hprod_mom]

private def revFin (p : ℕ) : Fin p ≃ Fin p :=
  { toFun := fun r ↦ ⟨p - 1 - r.1, by have := r.2; omega⟩
    invFun := fun r ↦ ⟨p - 1 - r.1, by have := r.2; omega⟩
    left_inv := fun r ↦ Fin.ext (by have := r.2; dsimp only; omega)
    right_inv := fun r ↦ Fin.ext (by have := r.2; dsimp only; omega) }

private def revFinSucc (p : ℕ) : Fin (p + 1) ≃ Fin (p + 1) :=
  { toFun := fun s ↦ ⟨p - s.1, by have := s.2; omega⟩
    invFun := fun s ↦ ⟨p - s.1, by have := s.2; omega⟩
    left_inv := fun s ↦ Fin.ext (by have := s.2; dsimp only; omega)
    right_inv := fun s ↦ Fin.ext (by have := s.2; dsimp only; omega) }

/-- Moment upper bound of order $2\alpha$ ($\alpha \ge 1$) for row sums of
`randomMatrixProd` of `p ≥ 1` independent matrices with i.i.d. centered entries
in $L^{2\alpha}$. -/
theorem exists_const_rowSum_rpow_randomMatrixProd
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ),
        (∀ q, 1 ≤ dims q) →
        iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ →
        (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) →
        (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) →
        (∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) →
        ∀ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩),
          let P := randomMatrixProd A dims
          ∫ ω, |∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩), P ω i j| ^ (2 * α) ∂μ ≤
            C * (∏ r : Fin p, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ α *
              ∏ r : Fin p, ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ := by
  obtain ⟨C, hC0, hC⟩ := exists_const_colSum_rpow_randomMatrixProd hp hα
  refine ⟨C, hC0, ?_⟩
  intro Ω _ μ _ A dims hdims hindep hiid hmean hmom i P
  let A_rev : Fin p → ℕ → ℕ → Ω → ℝ := fun r a b ω ↦ A ⟨p - 1 - r.1, by omega⟩ b a ω
  let dims_rev : Fin (p + 1) → ℕ := fun s ↦ dims ⟨p - s.1, by omega⟩
  have hindep_rev : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A_rev q.1 q.2.1 q.2.2) μ :=
    iIndepFun.precomp (f := fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2)
      (g := fun q : Fin p × ℕ × ℕ ↦ (revFin p q.1, q.2.2, q.2.1))
      (fun q₁ q₂ h ↦ by
        rcases q₁ with ⟨r₁, a₁, b₁⟩; rcases q₂ with ⟨r₂, a₂, b₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext ((revFin p).injective h.1) (Prod.ext h.2.2 h.2.1)) hindep
  have hdim_last : dims_rev ⟨p, Nat.lt_succ_self p⟩ = dims ⟨0, Nat.zero_lt_succ p⟩ := by
    dsimp only [dims_rev]; simp
  have hdim_zero : dims_rev ⟨0, Nat.zero_lt_succ p⟩ = dims ⟨p, Nat.lt_succ_self p⟩ := by
    dsimp only [dims_rev]; simp
  let i_rev : Fin (dims_rev ⟨p, Nat.lt_succ_self p⟩) :=
    Fin.cast hdim_last.symm i
  have hbound := hC A_rev dims_rev (fun s ↦ hdims _) hindep_rev
    (fun r a b ↦ hiid _ b a) (fun r ↦ hmean _) (fun r ↦ hmom _) i_rev
  have hLHS : (fun ω ↦ |∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩), P ω i j| ^ (2 * α)) =
      fun ω ↦ |∑ j : Fin (dims_rev ⟨0, Nat.zero_lt_succ p⟩),
        randomMatrixProd A_rev dims_rev ω j i_rev| ^ (2 * α) := by
    ext ω; congr 2
    refine Finset.sum_bij' (fun j _ ↦ Fin.cast hdim_zero.symm j)
      (fun j _ ↦ Fin.cast hdim_zero j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _) (fun j _ ↦ Fin.ext rfl) (fun j _ ↦ Fin.ext rfl)
      fun j _ ↦ ?_
    have htr := randomMatrixProd_transpose_apply A dims ω i j
    rw [Matrix.transpose_apply] at htr
    convert htr using 2 <;> exact Fin.ext rfl
  have hprod_dims : (∏ r : Fin p, (dims_rev ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) =
      ∏ r : Fin p, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) := by
    refine Fintype.prod_equiv (revFin p) _ _ fun r ↦ ?_
    dsimp only [dims_rev, revFin, Equiv.coe_fn_mk]
    congr 2; ext; dsimp only; have := r.2; omega
  have hprod_mom : (∏ r : Fin p, ∫ ω, |A_rev r 0 0 ω| ^ (2 * α) ∂μ) =
      ∏ r : Fin p, ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ :=
    Fintype.prod_equiv (revFin p) _ _ fun r ↦ rfl
  rw [hLHS]
  refine hbound.trans_eq ?_
  rw [hprod_dims, hprod_mom]

private lemma colSum_sq_single_step_le {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {d m_last : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m_last)
        (a : Fin d → ℝ) (B : Fin d → Fin m_last → Ω → ℝ),
        iIndepFun (Function.uncurry B) μ →
        (∀ j k, IdentDistrib (B j k) (B ⟨0, hd⟩ ⟨0, hm⟩) μ μ) →
        ∫ ω, B ⟨0, hd⟩ ⟨0, hm⟩ ω ∂μ = 0 →
        ∫ ω, (B ⟨0, hd⟩ ⟨0, hm⟩ ω) ^ 2 ∂μ = 1 →
        MemLp (B ⟨0, hd⟩ ⟨0, hm⟩) (ENNReal.ofReal (2 * α)) μ →
        ∫ ω, |∑ k : Fin m_last,
            ((∑ j : Fin d, a j * B j k ω) ^ 2 - ∑ j : Fin d, (a j) ^ 2)| ^ α ∂μ ≤
          K * (m_last : ℝ) * (d : ℝ) ^ (α - 1) * (∑ j : Fin d, |a j| ^ (2 * α)) *
            ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (2 * α) ∂μ := by
  obtain ⟨K_ros, hKros0, hKros⟩ := single_step_linear_rpow_le (α := α) (by linarith)
  have h2α0 : 0 < 2 * α := by linarith
  have hα0 : 0 < α := by linarith
  have h2le_2α : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * α) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨2 * 2 ^ α * K_ros, mul_nonneg (mul_nonneg zero_le_two (by positivity)) hKros0, ?_⟩
  intro Ω _ μ _ d m_last hd hm a B hindep hiid hmean0 hvar0 hmom0
  let M2α : ℝ := ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (2 * α) ∂μ
  have hM2α_nn : 0 ≤ M2α := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hB_ae : ∀ j k, AEMeasurable (B j k) μ :=
    fun j k ↦ ((hiid j k).symm.memLp_snd hmom0).aemeasurable
  let S : Fin m_last → Ω → ℝ := fun k ω ↦ ∑ j : Fin d, a j * B j k ω
  let c : ℝ := ∑ j : Fin d, (a j) ^ 2
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let Y : Fin m_last → Ω → ℝ := fun k ω ↦ (S k ω) ^ 2 - c
  have hY_indep : iIndepFun Y μ :=
    (iIndepFun_col_of_uncurry hindep hB_ae).comp
      (fun _ (v : Fin d → ℝ) ↦ (∑ j : Fin d, a j * v j) ^ 2 - c)
      (fun _ ↦ ((Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply j)).pow_const 2).sub measurable_const)
  have hS_Lp : ∀ k : Fin m_last, MemLp (S k) (ENNReal.ofReal (2 * α)) μ := fun k ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      ((hiid j k).symm.memLp_snd hmom0).const_mul (a j)
  have hY_Lp : ∀ k : Fin m_last, MemLp (Y k) (ENNReal.ofReal α) μ := fun k ↦ by
    have hsq : MemLp (fun ω ↦ (S k ω) ^ 2) (ENNReal.ofReal α) μ := by
      have h := (memLp_rpow_of_memLp_abs two_pos h2α0 (hS_Lp k)).ae_eq
        (ae_of_all _ fun ω ↦ by
          change |S k ω| ^ (2 : ℝ) = (S k ω) ^ 2; rw [Real.rpow_two, sq_abs])
      rwa [show (2 * α) / 2 = α by ring] at h
    exact hsq.sub (memLp_const c)
  have hY_mean : ∀ k : Fin m_last, ∫ ω, Y k ω ∂μ = 0 := fun k ↦ by
    have hk_ind : iIndepFun (fun j : Fin d ↦ fun ω ↦ a j * B j k ω) μ :=
      (hindep.precomp (g := fun j : Fin d ↦ (j, k))
        fun _ _ h ↦ (Prod.mk.inj h).1).comp
        (fun j x ↦ a j * x) fun _ ↦ measurable_const.mul measurable_id
    have hS2_int : Integrable (fun ω ↦ (S k ω) ^ 2) μ :=
      ((hS_Lp k).mono_exponent h2le_2α).integrable_sq
    have hpyth := integral_sq_sum_of_iIndepFun Finset.univ hk_ind
      (fun j _ ↦ by rw [integral_const_mul, (hiid j k).integral_eq, hmean0, mul_zero])
      (fun j _ ↦ (((hiid j k).symm.memLp_snd hmom0).mono_exponent h2le_2α).const_mul (a j))
    have hsum_c : (∑ j : Fin d, ∫ ω, (a j * B j k ω) ^ 2 ∂μ) = c := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : (fun ω ↦ (a j * B j k ω) ^ 2) = fun ω ↦ (a j) ^ 2 * (B j k ω) ^ 2 := by
        ext ω; ring
      rw [hsq, integral_const_mul, (hiid j k).sq.integral_eq, hvar0, mul_one]
    dsimp only [Y]
    rw [integral_sub hS2_int (integrable_const c), integral_const, probReal_univ, one_smul]
    change ∫ ω, (S k ω) ^ 2 ∂μ - c = 0
    rw [hpyth, hsum_c, sub_self]
  have hY_mom : ∀ k : Fin m_last, ∫ ω, |Y k ω| ^ α ∂μ ≤
      2 ^ α * K_ros * (d : ℝ) ^ (α - 1) * (∑ j : Fin d, |a j| ^ (2 * α)) * M2α := fun k ↦ by
    have hk_ind : iIndepFun (fun j : Fin d ↦ B j k) μ :=
      hindep.precomp (g := fun j : Fin d ↦ (j, k)) fun _ _ h ↦ (Prod.mk.inj h).1
    have hk_iid : ∀ j : Fin d, IdentDistrib (B j k) (B ⟨0, hd⟩ k) μ μ :=
      fun j ↦ (hiid j k).trans (hiid ⟨0, hd⟩ k).symm
    have h0_mean : ∫ ω, B ⟨0, hd⟩ k ω ∂μ = 0 :=
      (hiid ⟨0, hd⟩ k).integral_eq.trans hmean0
    have h0_Lp : MemLp (B ⟨0, hd⟩ k) (ENNReal.ofReal (2 * α)) μ :=
      (hiid ⟨0, hd⟩ k).symm.memLp_snd hmom0
    obtain ⟨hS_2α_int, hS_bound⟩ := hKros hd a (fun j ↦ B j k) hk_ind hk_iid h0_mean h0_Lp
    have h0_mom : ∫ ω, |B ⟨0, hd⟩ k ω| ^ (2 * α) ∂μ = M2α :=
      identDistrib_integral_abs_rpow (hiid ⟨0, hd⟩ k) (2 * α)
    rw [h0_mom, max_eq_left hα₁] at hS_bound
    have hS2α_eq : (fun ω ↦ ((S k ω) ^ 2) ^ α) = fun ω ↦ |S k ω| ^ (2 * α) := by
      ext ω; rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      push_cast; ring_nf
    have hS2_int : Integrable (fun ω ↦ (S k ω) ^ 2) μ :=
      ((hS_Lp k).mono_exponent h2le_2α).integrable_sq
    have hS2α_int' : Integrable (fun ω ↦ ((S k ω) ^ 2) ^ α) μ := hS2α_eq ▸ hS_2α_int
    have hc_le : c ^ α ≤ ∫ ω, |S k ω| ^ (2 * α) ∂μ := by
      have hjen := rpow_integral_le_integral_rpow hα₁ (ae_of_all _ fun ω ↦ sq_nonneg (S k ω))
        hS2_int hS2α_int'
      have hS2_eq : ∫ ω, (S k ω) ^ 2 ∂μ = c := by
        have := hY_mean k
        dsimp only [Y] at this
        rw [integral_sub hS2_int (integrable_const c), integral_const, probReal_univ, one_smul]
          at this
        linarith
      rwa [hS2_eq, hS2α_eq] at hjen
    have hpt : ∀ ω, |Y k ω| ^ α ≤ 2 ^ (α - 1) * (|S k ω| ^ (2 * α) + c ^ α) := fun ω ↦ by
      have habs : |Y k ω| ≤ (S k ω) ^ 2 + c := by
        dsimp only [Y]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hc_nn])
      calc |Y k ω| ^ α
          ≤ ((S k ω) ^ 2 + c) ^ α := Real.rpow_le_rpow (abs_nonneg _) habs hα0.le
        _ ≤ 2 ^ (α - 1) * (((S k ω) ^ 2) ^ α + c ^ α) :=
            add_rpow_le_two_rpow_mul hα₁ (sq_nonneg _) hc_nn
        _ = 2 ^ (α - 1) * (|S k ω| ^ (2 * α) + c ^ α) := by
            have h1 := congrFun hS2α_eq ω
            rw [h1]
    have h1 := integral_mono (integrable_abs_rpow_of_memLp hα0 (hY_Lp k))
      ((hS_2α_int.add (integrable_const (c ^ α))).const_mul (2 ^ (α - 1))) hpt
    rw [integral_const_mul] at h1
    change ∫ ω, |Y k ω| ^ α ∂μ ≤
        2 ^ (α - 1) * ∫ ω, (|S k ω| ^ (2 * α) + c ^ α) ∂μ at h1
    rw [integral_add hS_2α_int (integrable_const (c ^ α)),
      integral_const, probReal_univ, one_smul] at h1
    have h2pow : (2 : ℝ) ^ (α - 1) * 2 = 2 ^ α := by
      rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
    calc ∫ ω, |Y k ω| ^ α ∂μ
        ≤ 2 ^ (α - 1) * (∫ ω, |S k ω| ^ (2 * α) ∂μ + ∫ ω, |S k ω| ^ (2 * α) ∂μ) :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 2 ^ α * ∫ ω, |S k ω| ^ (2 * α) ∂μ := by
          rw [show (∫ ω, |S k ω| ^ (2 * α) ∂μ) + ∫ ω, |S k ω| ^ (2 * α) ∂μ =
            2 * ∫ ω, |S k ω| ^ (2 * α) ∂μ by ring, ← mul_assoc, h2pow]
      _ ≤ 2 ^ α * (K_ros * (d : ℝ) ^ (α - 1) * (∑ j : Fin d, |a j| ^ (2 * α)) * M2α) :=
          mul_le_mul_of_nonneg_left hS_bound (by positivity)
      _ = 2 ^ α * K_ros * (d : ℝ) ^ (α - 1) * (∑ j : Fin d, |a j| ^ (2 * α)) * M2α := by ring
  have hvbe := integral_abs_sum_rpow_le_two_mul hα₁ hα₂ hY_indep
    (fun k ↦ (hY_Lp k).aemeasurable)
    (fun k ↦ integrable_abs_rpow_of_memLp hα0 (hY_Lp k)) hY_mean
  refine hvbe.trans ?_
  calc 2 * ∑ k : Fin m_last, ∫ ω, |Y k ω| ^ α ∂μ
      ≤ 2 * ((Finset.univ : Finset (Fin m_last)).card •
          (2 ^ α * K_ros * (d : ℝ) ^ (α - 1) * (∑ j : Fin d, |a j| ^ (2 * α)) * M2α)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ ↦ hY_mom k) zero_le_two
    _ = 2 * 2 ^ α * K_ros * (m_last : ℝ) * (d : ℝ) ^ (α - 1) *
          (∑ j : Fin d, |a j| ^ (2 * α)) * M2α := by
        simp [nsmul_eq_mul]; ring

/-- Concentration of order $\alpha \in [1, 2]$ for the sum of squared column sums of
`randomMatrixProd` with unit-variance entries in $L^{2\alpha}$. -/
theorem exists_const_colSum_sq_concentration_randomMatrixProd
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ),
        (∀ q, 1 ≤ dims q) →
        iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ →
        (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) →
        (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) →
        (∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1) →
        (∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) →
        let P := randomMatrixProd A dims
        let d_prod : ℝ := ∏ s : Fin (p + 1), (dims s : ℝ)
        ∫ ω, |∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩),
            (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩), P ω i j) ^ 2 -
          d_prod| ^ α ∂μ ≤
          C * d_prod ^ α *
            (∑ r : Fin p, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) *
            (∏ r : Fin p, ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨K, hK0, hK⟩ := colSum_sq_single_step_le hα₁ hα₂
  have h2α0 : 0 < 2 * α := by linarith
  have hα0 : 0 < α := by linarith
  induction q with
  | zero =>
    refine ⟨K, hK0, ?_⟩
    intro Ω _ μ _ A dims hdims hindep hiid hmean hvar hmom P d_prod
    let m₀ : ℕ := dims ⟨0, Nat.zero_lt_succ 1⟩
    let m₁ : ℕ := dims ⟨1, Nat.lt_succ_self 1⟩
    have hm₀1 : 1 ≤ m₀ := hdims ⟨0, Nat.zero_lt_succ 1⟩
    have hm₁1 : 1 ≤ m₁ := hdims ⟨1, Nat.lt_succ_self 1⟩
    have hm₀_pos : (0 : ℝ) < m₀ := by exact_mod_cast hm₀1
    have hm₁_pos : (0 : ℝ) < m₁ := by exact_mod_cast hm₁1
    have hsub_indep := iIndepFun_slice_uncurry (d := m₀) (m_last := m₁) hindep 0
    have hstep := hK hm₀1 hm₁1 (fun _ ↦ 1) (fun i j ↦ A 0 i.1 j.1) hsub_indep
      (fun i j ↦ (hiid 0 i.1 j.1).trans (hiid 0 0 0).symm)
      (hmean 0) (hvar 0) (hmom 0)
    have hLHS : (fun ω ↦ |∑ j : Fin m₁, (∑ i : Fin m₀, P ω i j) ^ 2 - d_prod| ^ α) =
        fun ω ↦ |∑ j : Fin m₁,
          ((∑ i : Fin m₀, 1 * A 0 i.1 j.1 ω) ^ 2 - ∑ _i : Fin m₀, (1 : ℝ) ^ 2)| ^ α := by
      ext ω
      dsimp only [P, d_prod, m₀, m₁]
      rw [Fin.prod_univ_two, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp only [Fin.isValue, randomMatrixProd_one, Matrix.of_apply, one_mul, one_pow,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [mul_comm (dims 0 : ℝ) (dims 1 : ℝ)]
      rfl
    have hm₁_exp : (m₁ : ℝ) = (m₁ : ℝ) ^ α * (m₁ : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add hm₁_pos, add_sub_cancel, Real.rpow_one]
    have hd_eq : d_prod = (m₀ : ℝ) * (m₁ : ℝ) := by dsimp only [d_prod]; rw [Fin.prod_univ_two]; rfl
    rw [hLHS]
    refine hstep.trans_eq ?_
    simp only [abs_one, Real.one_rpow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hd_eq, Real.mul_rpow hm₀_pos.le hm₁_pos.le, Fin.sum_univ_one, Fin.prod_univ_one]
    have hm₀_pow : (m₀ : ℝ) ^ (α - 1) * (m₀ : ℝ) = (m₀ : ℝ) ^ α := by
      rw [← Real.rpow_add_one hm₀_pos.ne', sub_add_cancel]
    calc K * (m₁ : ℝ) * (m₀ : ℝ) ^ (α - 1) * (m₀ : ℝ) * ∫ ω, |A 0 0 0 ω| ^ (2 * α) ∂μ
        = K * (((m₀ : ℝ) ^ (α - 1) * (m₀ : ℝ)) * (m₁ : ℝ)) * ∫ ω, |A 0 0 0 ω| ^ (2 * α) ∂μ := by
            ring
      _ = K * ((m₀ : ℝ) ^ α * ((m₁ : ℝ) ^ α * (m₁ : ℝ) ^ (1 - α))) *
            ∫ ω, |A 0 0 0 ω| ^ (2 * α) ∂μ := by
            rw [hm₀_pow, ← hm₁_exp]
      _ = K * ((m₀ : ℝ) ^ α * (m₁ : ℝ) ^ α) *
            (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ (1 - α) * ∫ ω, |A 0 0 0 ω| ^ (2 * α) ∂μ := by
            ring
  | succ q ih =>
    obtain ⟨C', hC'0, hC'⟩ := ih (Nat.succ_pos q)
    obtain ⟨C_col', hCcol'0, hCcol'⟩ := exists_const_colSum_rpow_randomMatrixProd (p := q + 1)
      (Nat.succ_pos q) hα₁
    let C : ℝ := 2 ^ (α - 1) * max (K * C_col') C'
    refine ⟨C, mul_nonneg (by positivity) (le_max_of_le_right hC'0), ?_⟩
    intro Ω _ μ _ A dims hdims hindep hiid hmean hvar hmom P d_prod
    let p' : ℕ := q + 1
    let A' := prefixArray A
    let dims' := prefixDims dims
    let r_last : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
    let d : ℕ := dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
    let m₀ : ℕ := dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩
    let m_last : ℕ := dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
    have hd1 : 1 ≤ d := hdims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
    have hm_last1 : 1 ≤ m_last := hdims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hm_last_pos : (0 : ℝ) < m_last := by exact_mod_cast hm_last1
    have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ :=
      fun r a b ↦ ((hiid r a b).symm.memLp_snd (hmom r)).aemeasurable
    have hindep' := iIndepFun_init_of_succ hindep
    let P' := randomMatrixProd A' dims'
    let B_mat := lastSliceMat A dims
    have hind_split := indepFun_randomMatrixProd_init_last dims hindep hA_ae
    have hP'_ae : AEMeasurable P' μ :=
      aemeasurable_randomMatrixProd (A := A') dims' fun r a b ↦ hA_ae _ a b
    have hB_ae := aemeasurable_matrix_of (m := d) (n := m_last) (hA_ae r_last)
    let d_prod' : ℝ := ∏ s : Fin (p' + 1), (dims' s : ℝ)
    have hd_prod_eq : d_prod = (m_last : ℝ) * d_prod' := by
      dsimp only [d_prod, d_prod']; rw [Fin.prod_univ_castSucc, mul_comm]; rfl
    have hcol_ih : ∀ k : Fin d,
        MemLp (fun ω ↦ ∑ i : Fin m₀, P' ω i k) (ENNReal.ofReal (2 * α)) μ ∧
        ∫ ω, |∑ i : Fin m₀, P' ω i k| ^ (2 * α) ∂μ ≤
          C_col' * (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α *
            ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ := fun k ↦
      ⟨memLp_colSum_randomMatrixProd (Nat.succ_pos q) (by linarith) A' dims' hindep'
          (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom _) k,
        hCcol' A' dims' (fun s ↦ hdims _) hindep' (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _)
          (fun r ↦ hmom _) k⟩
    let S' : Matrix (Fin m₀) (Fin d) ℝ → Fin d → ℝ := fun M k ↦ ∑ i : Fin m₀, M i k
    let T₁ : Ω → ℝ := fun ω ↦
      ∑ l : Fin m_last, (∑ i : Fin m₀, P ω i l) ^ 2 - (m_last : ℝ) * ∑ k : Fin d, (S' (P' ω) k) ^ 2
    let T₂ : Ω → ℝ := fun ω ↦
      (m_last : ℝ) * (∑ k : Fin d, (S' (P' ω) k) ^ 2 - d_prod')
    have hsplit_eq : ∀ ω,
        (∑ l : Fin m_last, (∑ i : Fin m₀, P ω i l) ^ 2 - d_prod) = T₁ ω + T₂ ω := fun ω ↦ by
      dsimp only [T₁, T₂]; rw [hd_prod_eq]; ring
    let M2α_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (2 * α) ∂μ
    have hM2α_last_nn : 0 ≤ M2α_last := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hM2α_last_ge1 : 1 ≤ M2α_last := by
      have hsq_int : Integrable (fun ω ↦ (A r_last 0 0 ω) ^ 2) μ :=
        ((hmom r_last).mono_exponent (by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          exact ENNReal.ofReal_le_ofReal (by linarith))).integrable_sq
      have h1 := integral_sq_rpow_le_four hα₁ (hmom r_last)
      rwa [hvar r_last, Real.one_rpow] at h1
    let F : Matrix (Fin m₀) (Fin d) ℝ → Matrix (Fin d) (Fin m_last) ℝ → ℝ := fun M b ↦
      |∑ l : Fin m_last, ((∑ k : Fin d, S' M k * b k l) ^ 2 - ∑ k : Fin d, (S' M k) ^ 2)| ^ α
    have hF_meas : Measurable (Function.uncurry F) :=
      (measurable_abs_rpow α).comp
        ((Finset.measurable_sum Finset.univ fun l _ ↦
          ((Finset.measurable_sum Finset.univ fun k _ ↦
            (Finset.measurable_sum Finset.univ fun _ _ ↦
              measurable_fst.eval_matrix).mul measurable_snd.eval_matrix).pow_const 2).sub
            (Finset.measurable_sum Finset.univ fun k _ ↦
              (Finset.measurable_sum Finset.univ fun _ _ ↦
                measurable_fst.eval_matrix).pow_const 2)))
    let G : Matrix (Fin m₀) (Fin d) ℝ → ℝ := fun M ↦
      K * (m_last : ℝ) * (d : ℝ) ^ (α - 1) * (∑ k : Fin d, |S' M k| ^ (2 * α)) * M2α_last
    have hS'_int : ∀ k : Fin d, Integrable (fun ω ↦ |S' (P' ω) k| ^ (2 * α)) μ :=
      fun k ↦ integrable_abs_rpow_of_memLp h2α0 (hcol_ih k).1
    have hG_int : Integrable (fun ω ↦ G (P' ω)) μ :=
      ((integrable_finsetSum Finset.univ fun k _ ↦ hS'_int k).const_mul _).mul_const M2α_last
    have hB_indep := iIndepFun_slice_uncurry (d := d) (m_last := m_last) hindep r_last
    have hcond : ∀ M, Integrable (fun ω ↦ F M (B_mat ω)) μ ∧
        ∫ ω, F M (B_mat ω) ∂μ ≤ G M := fun M ↦ by
      let B_fin : Fin d → Fin m_last → Ω → ℝ := fun k l ω ↦ A r_last k.1 l.1 ω
      have hstep := hK hd1 hm_last1 (S' M) B_fin hB_indep
        (fun k l ↦ (hiid r_last k.1 l.1).trans (hiid r_last 0 0).symm)
        ((hiid r_last 0 0).integral_eq.trans (hmean r_last))
        ((hiid r_last 0 0).sq.integral_eq.trans (hvar r_last))
        ((hiid r_last 0 0).symm.memLp_snd (hmom r_last))
      have hF_eq : (fun ω ↦ F M (B_mat ω)) = fun ω ↦
          |∑ l : Fin m_last,
            ((∑ k : Fin d, S' M k * B_fin k l ω) ^ 2 - ∑ k : Fin d, (S' M k) ^ 2)| ^ α := by rfl
      have hm0 : ∫ ω, |B_fin ⟨0, hd1⟩ ⟨0, hm_last1⟩ ω| ^ (2 * α) ∂μ = M2α_last :=
        identDistrib_integral_abs_rpow (hiid r_last 0 0) (2 * α)
      have hS_Lp : ∀ l : Fin m_last,
          MemLp (fun ω ↦ ∑ k : Fin d, S' M k * B_fin k l ω) (ENNReal.ofReal (2 * α)) μ := fun l ↦
        memLp_finsetSum Finset.univ fun k _ ↦
          ((hiid r_last k.1 l.1).symm.memLp_snd (hmom r_last)).const_mul (S' M k)
      have hint : Integrable (fun ω ↦ F M (B_mat ω)) μ := by
        have hsum_Lp : MemLp (fun ω ↦ ∑ l : Fin m_last,
              ((∑ k : Fin d, S' M k * B_fin k l ω) ^ 2 - ∑ k : Fin d, (S' M k) ^ 2))
            (ENNReal.ofReal α) μ :=
          memLp_finsetSum Finset.univ fun l _ ↦ by
            have hsq := (memLp_rpow_of_memLp_abs two_pos h2α0 (hS_Lp l)).ae_eq
              (ae_of_all _ fun ω ↦ by
                change |∑ k : Fin d, S' M k * B_fin k l ω| ^ (2 : ℝ) =
                  (∑ k : Fin d, S' M k * B_fin k l ω) ^ 2
                rw [Real.rpow_two, sq_abs])
            rw [show (2 * α) / 2 = α by ring] at hsq
            exact hsq.sub (memLp_const _)
        exact integrable_abs_rpow_of_memLp hα0 hsum_Lp
      exact ⟨hint, hstep.trans_eq (by rw [hm0])⟩
    obtain ⟨hT₁_int, hT₁_le⟩ := indepFun_integral_le_of_cond hind_split hP'_ae hB_ae hF_meas
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hG_int
      (fun M ↦ (hcond M).1) (fun M ↦ (hcond M).2)
    have hT₁_eq : (fun ω ↦ |T₁ ω| ^ α) = fun ω ↦ F (P' ω) (B_mat ω) := by
      ext ω
      dsimp only [T₁, F, P, P', B_mat, S']
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, randomMatrixProd_succ]
      congr 2; refine congrArg (· - _) (Finset.sum_congr rfl fun l _ ↦ ?_)
      simp_rw [Matrix.mul_apply, Matrix.of_apply]; rw [Finset.sum_comm]
      exact congrArg (· ^ 2) (Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm)
    have hT₁_int' : Integrable (fun ω ↦ |T₁ ω| ^ α) μ := hT₁_eq ▸ hT₁_int
    let prodM2α' : ℝ := ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ
    let prodM2α : ℝ := ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ
    have hprodM_eq : prodM2α = prodM2α' * M2α_last := by
      dsimp only [prodM2α, prodM2α', M2α_last]; rw [Fin.prod_univ_castSucc]; rfl
    have hT₁_bound : ∫ ω, |T₁ ω| ^ α ∂μ ≤
        K * C_col' * d_prod ^ α * (m_last : ℝ) ^ (1 - α) * prodM2α := by
      have hG_eval : ∫ ω, G (P' ω) ∂μ =
          K * (m_last : ℝ) * (d : ℝ) ^ (α - 1) *
            (∑ k : Fin d, ∫ ω, |S' (P' ω) k| ^ (2 * α) ∂μ) * M2α_last := by
        dsimp only [G]
        rw [integral_mul_const, integral_const_mul, integral_finsetSum Finset.univ
          fun k _ ↦ hS'_int k]
      set B_col : ℝ := C_col' * (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α *
        prodM2α'
      have hsum_col : ∑ k : Fin d, ∫ ω, |S' (P' ω) k| ^ (2 * α) ∂μ ≤ (d : ℝ) * B_col := by
        calc ∑ k : Fin d, ∫ ω, |S' (P' ω) k| ^ (2 * α) ∂μ
            ≤ (Finset.univ : Finset (Fin d)).card • B_col :=
              Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ ↦ (hcol_ih k).2
          _ = (d : ℝ) * B_col := by simp
      have hd_pow : (d : ℝ) ^ (α - 1) * (d : ℝ) = (d : ℝ) ^ α := by
        rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
      have hd_prod'_eq : (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) * (d : ℝ) =
          d_prod' := by
        dsimp only [d_prod']; symm; rw [Fin.prod_univ_castSucc]; rfl
      have hm_exp : (m_last : ℝ) = (m_last : ℝ) ^ α * (m_last : ℝ) ^ (1 - α) := by
        rw [← Real.rpow_add hm_last_pos, add_sub_cancel, Real.rpow_one]
      calc ∫ ω, |T₁ ω| ^ α ∂μ
          ≤ ∫ ω, G (P' ω) ∂μ := hT₁_eq ▸ hT₁_le
        _ = K * (m_last : ℝ) * (d : ℝ) ^ (α - 1) *
              (∑ k : Fin d, ∫ ω, |S' (P' ω) k| ^ (2 * α) ∂μ) * M2α_last := hG_eval
        _ ≤ K * (m_last : ℝ) * (d : ℝ) ^ (α - 1) * ((d : ℝ) * B_col) * M2α_last :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_col (by positivity)) hM2α_last_nn
        _ = K * C_col' * (m_last : ℝ) *
              (((∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ α) *
                ((d : ℝ) ^ (α - 1) * (d : ℝ))) * (prodM2α' * M2α_last) := by
            dsimp only [B_col]; ring
        _ = K * C_col' * (m_last : ℝ) * (d_prod' ^ α) * prodM2α := by
            rw [hd_pow, ← Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
              hd_pos.le, hd_prod'_eq, hprodM_eq]
        _ = K * C_col' * ((m_last : ℝ) ^ α * (m_last : ℝ) ^ (1 - α)) *
              (d_prod' ^ α) * prodM2α := by rw [← hm_exp]
        _ = K * C_col' * d_prod ^ α * (m_last : ℝ) ^ (1 - α) * prodM2α := by
            rw [hd_prod_eq, Real.mul_rpow hm_last_pos.le
              (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]; ring
    have hT₂_eq : (fun ω ↦ |T₂ ω| ^ α) =
        fun ω ↦ (m_last : ℝ) ^ α * |∑ k : Fin d, (S' (P' ω) k) ^ 2 - d_prod'| ^ α := by
      ext ω
      dsimp only [T₂]
      rw [abs_mul, abs_of_nonneg hm_last_pos.le, Real.mul_rpow hm_last_pos.le (abs_nonneg _)]
    have hT₂_int : Integrable (fun ω ↦ |T₂ ω| ^ α) μ := by
      have hsum_Lp : MemLp (fun ω ↦ ∑ k : Fin d, (S' (P' ω) k) ^ 2 - d_prod')
          (ENNReal.ofReal α) μ :=
        (memLp_finsetSum Finset.univ fun k _ ↦ by
          have h := (memLp_rpow_of_memLp_abs two_pos h2α0 (hcol_ih k).1).ae_eq
            (ae_of_all _ fun ω ↦ by
              change |S' (P' ω) k| ^ (2 : ℝ) = (S' (P' ω) k) ^ 2; rw [Real.rpow_two, sq_abs])
          rwa [show (2 * α) / 2 = α by ring] at h).sub (memLp_const _)
      rw [hT₂_eq]
      exact (integrable_abs_rpow_of_memLp hα0 hsum_Lp).const_mul _
    have hT₂_bound : ∫ ω, |T₂ ω| ^ α ∂μ ≤
        C' * d_prod ^ α * (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) *
          prodM2α := by
      have hih := hC' A' dims' (fun s ↦ hdims _) hindep' (fun r a b ↦ hiid _ a b)
        (fun r ↦ hmean _) (fun r ↦ hvar _) (fun r ↦ hmom _)
      rw [hT₂_eq, integral_const_mul]
      calc (m_last : ℝ) ^ α * ∫ ω, |∑ k : Fin d, (S' (P' ω) k) ^ 2 - d_prod'| ^ α ∂μ
          ≤ (m_last : ℝ) ^ α *
              (C' * d_prod' ^ α *
                (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) *
                prodM2α') :=
            mul_le_mul_of_nonneg_left hih (Real.rpow_nonneg hm_last_pos.le _)
        _ = C' * ((m_last : ℝ) ^ α * d_prod' ^ α) *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) * prodM2α' := by
            ring
        _ = C' * d_prod ^ α *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) * prodM2α' := by
            rw [hd_prod_eq, Real.mul_rpow hm_last_pos.le
              (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
        _ ≤ C' * d_prod ^ α *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) *
              (prodM2α' * M2α_last) := by
            have hnn : 0 ≤ C' * d_prod ^ α *
                (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) * prodM2α' :=
              mul_nonneg (mul_nonneg (mul_nonneg hC'0 (Real.rpow_nonneg
                (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _))
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
                (Finset.prod_nonneg fun _ _ ↦
                  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            simpa only [mul_assoc] using le_mul_of_one_le_right hnn hM2α_last_ge1
        _ = C' * d_prod ^ α *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) * prodM2α := by
            rw [← hprodM_eq]
    have hLHS_int : Integrable (fun ω ↦ |T₁ ω + T₂ ω| ^ α) μ := by
      have haesm : AEStronglyMeasurable (fun ω ↦ |T₁ ω + T₂ ω| ^ α) μ := by
        have hP_col_ae : ∀ l : Fin m_last, AEMeasurable (fun ω ↦ ∑ i : Fin m₀, P ω i l) μ :=
          fun l ↦ Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
            aemeasurable_randomMatrixProd_apply dims hA_ae i l
        have hsum_ae : AEMeasurable (fun ω ↦ T₁ ω + T₂ ω) μ := by
          have heq' : (fun ω ↦ T₁ ω + T₂ ω) =
              fun ω ↦ ∑ l : Fin m_last, (∑ i : Fin m₀, P ω i l) ^ 2 - d_prod :=
            funext fun ω ↦ (hsplit_eq ω).symm
          rw [heq']
          exact (Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦
            (hP_col_ae l).pow_const 2).sub aemeasurable_const
        exact ((measurable_abs_rpow α).comp_aemeasurable hsum_ae).aestronglyMeasurable
      refine ((hT₁_int'.add hT₂_int).const_mul (2 ^ (α - 1))).mono' haesm
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact abs_add_rpow_le_two_rpow_mul hα₁ (T₁ ω) (T₂ ω))
    have hsum_split : (∑ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) =
        (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) +
          (m_last : ℝ) ^ (1 - α) := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hM : ∫ ω, |T₁ ω + T₂ ω| ^ α ∂μ ≤
        2 ^ (α - 1) * (∫ ω, |T₁ ω| ^ α ∂μ + ∫ ω, |T₂ ω| ^ α ∂μ) := by
      have h1 := integral_mono hLHS_int ((hT₁_int'.add hT₂_int).const_mul (2 ^ (α - 1)))
        fun ω ↦ abs_add_rpow_le_two_rpow_mul hα₁ (T₁ ω) (T₂ ω)
      rw [integral_const_mul] at h1
      change _ ≤ 2 ^ (α - 1) * ∫ a, (|T₁ a| ^ α + |T₂ a| ^ α) ∂μ at h1
      rwa [integral_add hT₁_int' hT₂_int] at h1
    have hLHS_eq :
        (fun ω ↦ |∑ l : Fin m_last, (∑ i : Fin m₀, P ω i l) ^ 2 - d_prod| ^ α) =
        fun ω ↦ |T₁ ω + T₂ ω| ^ α := funext fun ω ↦ by rw [hsplit_eq ω]
    rw [hLHS_eq]
    have hD_nn : 0 ≤ d_prod ^ α * prodM2α :=
      mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)
        (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hm_nn : 0 ≤ (m_last : ℝ) ^ (1 - α) := Real.rpow_nonneg hm_last_pos.le _
    have hih_sum_nn : 0 ≤ ∑ r : Fin p',
        (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hM1 : K * C_col' ≤ max (K * C_col') C' := le_max_left _ _
    have hM2 : C' ≤ max (K * C_col') C' := le_max_right _ _
    calc ∫ ω, |T₁ ω + T₂ ω| ^ α ∂μ
        ≤ 2 ^ (α - 1) * (∫ ω, |T₁ ω| ^ α ∂μ + ∫ ω, |T₂ ω| ^ α ∂μ) := hM
      _ ≤ 2 ^ (α - 1) *
            (K * C_col' * d_prod ^ α * (m_last : ℝ) ^ (1 - α) * prodM2α +
            C' * d_prod ^ α *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) * prodM2α) :=
          mul_le_mul_of_nonneg_left (add_le_add hT₁_bound hT₂_bound) (by positivity)
      _ ≤ 2 ^ (α - 1) *
            (max (K * C_col') C' * d_prod ^ α * (m_last : ℝ) ^ (1 - α) * prodM2α +
            max (K * C_col') C' * d_prod ^ α *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) * prodM2α) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · nlinarith [mul_nonneg hD_nn hm_nn]
          · nlinarith [mul_nonneg hD_nn hih_sum_nn]
      _ = C * d_prod ^ α *
            (∑ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) *
            prodM2α := by
          rw [hsum_split]; dsimp only [C]; ring

/-- Concentration of order $\alpha \in [1, 2]$ for the sum of squared row sums of
`randomMatrixProd` with unit-variance entries in $L^{2\alpha}$. -/
theorem exists_const_rowSum_sq_concentration_randomMatrixProd
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ),
        (∀ q, 1 ≤ dims q) →
        iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ →
        (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) →
        (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) →
        (∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1) →
        (∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) →
        let P := randomMatrixProd A dims
        let d_prod : ℝ := ∏ s : Fin (p + 1), (dims s : ℝ)
        ∫ ω, |∑ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩),
            (∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩), P ω i j) ^ 2 -
          d_prod| ^ α ∂μ ≤
          C * d_prod ^ α *
            (∑ r : Fin p, (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ) ^ (1 - α)) *
            (∏ r : Fin p, ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ) := by
  obtain ⟨C, hC0, hC⟩ := exists_const_colSum_sq_concentration_randomMatrixProd hp hα₁ hα₂
  refine ⟨C, hC0, ?_⟩
  intro Ω _ μ _ A dims hdims hindep hiid hmean hvar hmom P d_prod
  let A_rev : Fin p → ℕ → ℕ → Ω → ℝ := fun r a b ω ↦ A ⟨p - 1 - r.1, by omega⟩ b a ω
  let dims_rev : Fin (p + 1) → ℕ := fun s ↦ dims ⟨p - s.1, by omega⟩
  have hindep_rev : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A_rev q.1 q.2.1 q.2.2) μ :=
    iIndepFun.precomp (f := fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2)
      (g := fun q : Fin p × ℕ × ℕ ↦ (revFin p q.1, q.2.2, q.2.1))
      (fun q₁ q₂ h ↦ by
        rcases q₁ with ⟨r₁, a₁, b₁⟩; rcases q₂ with ⟨r₂, a₂, b₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext ((revFin p).injective h.1) (Prod.ext h.2.2 h.2.1)) hindep
  have hdim_last : dims_rev ⟨p, Nat.lt_succ_self p⟩ = dims ⟨0, Nat.zero_lt_succ p⟩ := by
    dsimp only [dims_rev]; simp
  have hdim_zero : dims_rev ⟨0, Nat.zero_lt_succ p⟩ = dims ⟨p, Nat.lt_succ_self p⟩ := by
    dsimp only [dims_rev]; simp
  have hbound := hC A_rev dims_rev (fun s ↦ hdims _) hindep_rev
    (fun r a b ↦ hiid _ b a) (fun r ↦ hmean _) (fun r ↦ hvar _) (fun r ↦ hmom _)
  have hLHS :
      (fun ω ↦ |∑ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩),
        (∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩), P ω i j) ^ 2 - d_prod| ^ α) =
      fun ω ↦ |∑ i : Fin (dims_rev ⟨p, Nat.lt_succ_self p⟩),
        (∑ j : Fin (dims_rev ⟨0, Nat.zero_lt_succ p⟩),
          randomMatrixProd A_rev dims_rev ω j i) ^ 2 -
        ∏ s : Fin (p + 1), (dims_rev s : ℝ)| ^ α := by
    ext ω
    congr 2
    have hsum :
        (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩),
          (∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩), P ω i j) ^ 2) =
        ∑ i : Fin (dims_rev ⟨p, Nat.lt_succ_self p⟩),
          (∑ j : Fin (dims_rev ⟨0, Nat.zero_lt_succ p⟩),
            randomMatrixProd A_rev dims_rev ω j i) ^ 2 := by
      refine Finset.sum_bij' (fun i _ ↦ Fin.cast hdim_last.symm i)
        (fun i _ ↦ Fin.cast hdim_last i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl)
        fun i _ ↦ ?_
      congr 1
      refine Finset.sum_bij' (fun j _ ↦ Fin.cast hdim_zero.symm j)
        (fun j _ ↦ Fin.cast hdim_zero j) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl)
        fun j _ ↦ ?_
      have htr := randomMatrixProd_transpose_apply A dims ω i j
      rw [Matrix.transpose_apply] at htr
      convert htr using 2 <;> exact Fin.ext rfl
    have hd_rev : d_prod = ∏ s : Fin (p + 1), (dims_rev s : ℝ) := by
      symm
      refine Fintype.prod_equiv (revFinSucc p) _ _ fun s ↦ rfl
    rw [hsum, hd_rev]
  have hd_rev' : (∏ s : Fin (p + 1), (dims_rev s : ℝ)) = d_prod :=
    Fintype.prod_equiv (revFinSucc p) _ _ fun s ↦ rfl
  have hsum_dims : (∑ r : Fin p, (dims_rev ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (1 - α)) =
      ∑ r : Fin p, (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ) ^ (1 - α) := by
    refine Fintype.sum_equiv (revFin p) _ _ fun r ↦ ?_
    dsimp only [dims_rev, revFin, Equiv.coe_fn_mk]
    congr 3; ext; dsimp only; have := r.2; omega
  have hprod_mom : (∏ r : Fin p, ∫ ω, |A_rev r 0 0 ω| ^ (2 * α) ∂μ) =
      ∏ r : Fin p, ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ :=
    Fintype.prod_equiv (revFin p) _ _ fun r ↦ rfl
  rw [hLHS]
  refine hbound.trans_eq ?_
  rw [hd_rev', hsum_dims, hprod_mom]

end ColRowConcentration

end Papers.arxiv_2502_06711


