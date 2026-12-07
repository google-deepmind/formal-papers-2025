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

public import Papers.arxiv_2502_06711.ProductSplitting

import Papers.arxiv_2502_06711.BilinearConcentration

/-!
# Entry, Row, and Single-Matrix Moment and Concentration Estimates for Random Matrix Products

This module establishes the single-matrix $\ell^\infty \to \ell^\infty$ operator norm law of large
numbers in probability together with the moment identities, entrywise moment bounds, and row
variance concentration estimates for products of independent random matrices with i.i.d. centered
entries.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `tendsto_one_matrix_linfty_opNorm_inProb`,
  `tendstoInMeasure_one_matrix_linfty_opNorm`: convergence in probability of
  $n^{-1} \|A\|_{\ell^\infty \to \ell^\infty}$ to $\mathbb{E}[|A_{00}|]$ as $m, n \to \infty$ with
  $m = O(n)$ under finite moment of order $2\alpha$ ($\alpha > 1$).
* `exists_const_moment_randomMatrixProd_entry`,
  `integral_sq_randomMatrixProd_entry`: moment upper bound of order $2\alpha$
  ($\alpha \ge 1/2$) and exact second-moment identity for entries of `randomMatrixProd`.
* `exists_const_concentration_row_sq_randomMatrixProd`: $2\alpha$-moment
  concentration for row sums of squared entries of `randomMatrixProd` ($\alpha \ge 1$).

## Source correspondence

Formalizes Sections 2 and 3 (`\label{p.one.matrix}`, `\label{p.moment.entries}`, and
`\label{p.concentration.2}`) of Jean-Christophe Mourrat, *Operator
$\ell^\infty \to \ell^\infty$ norm of products of random matrices with iid entries*
(`arXiv:2502.06711`), `matrix_norms.tex`:

* `\label{p.one.matrix}`, `\label{s.one.mat}` (lines 230--236, 373--398):
  `tendsto_one_matrix_linfty_opNorm_inProb`,
  `tendstoInMeasure_one_matrix_linfty_opNorm`.
* `\label{p.moment.entries}`, `\label{e.var.identity}` (lines 612--654):
  `exists_const_moment_randomMatrixProd_entry`,
  `integral_sq_randomMatrixProd_entry`.
* `\label{p.concentration.2}` (lines 853--897):
  `exists_const_concentration_row_sq_randomMatrixProd`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator Topology Asymptotics

namespace Papers.arxiv_2502_06711

/-! ### 1. Single-Matrix Operator Norm Convergence in Probability -/

section OneMatrix

/-- Law of large numbers in probability for the $\ell^\infty \to \ell^\infty$ operator norm of a
single $m_k \times n_k$ random matrix with i.i.d. entries in $L^{2\alpha}$ ($\alpha > 1$) as
$m_k, n_k \to \infty$ with $m_k = O(n_k)$. -/
theorem tendsto_one_matrix_linfty_opNorm_inProb
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → ℕ → Ω → ℝ} {α : ℝ} (hα : 1 < α)
    (hindep : iIndepFun (Function.uncurry A) μ)
    (hiid : ∀ i j, IdentDistrib (A i j) (A 0 0) μ μ)
    (hmom : MemLp (A 0 0) (ENNReal.ofReal (2 * α)) μ)
    {m n : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hmO : (fun k ↦ (m k : ℝ)) =O[Filter.atTop] (fun k ↦ (n k : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun k ↦ μ.real {ω |
        ε ≤ |(n k : ℝ)⁻¹ * ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ -
          ∫ ω', |A 0 0 ω'| ∂μ|})
      Filter.atTop (nhds 0) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 ≤ 2 * α := by linarith
  have h1le_2α : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * α) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set μ₀ : ℝ := ∫ ω', |A 0 0 ω'| ∂μ
  have hμ₀_nn : 0 ≤ μ₀ := integral_nonneg fun _ ↦ abs_nonneg _
  set M₀ : ℝ := ∫ ω', |A 0 0 ω'| ^ (2 * α) ∂μ
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let Y : ℕ → ℕ → Ω → ℝ := fun i j ω ↦ |A i j ω| - μ₀
  have hA_Lp : ∀ i j, MemLp (A i j) (ENNReal.ofReal (2 * α)) μ :=
    fun i j ↦ (hiid i j).symm.memLp_snd hmom
  have hY_Lp : ∀ i j, MemLp (Y i j) (ENNReal.ofReal (2 * α)) μ := fun i j ↦
    ((hA_Lp i j).norm.ae_eq (ae_of_all _ fun ω ↦ Real.norm_eq_abs _)).sub (memLp_const μ₀)
  have hY_mean : ∀ i j, ∫ ω, Y i j ω ∂μ = 0 := fun i j ↦ by
    have hint : Integrable (fun ω ↦ |A i j ω|) μ :=
      ((hA_Lp i j).integrable h1le_2α).norm.congr (ae_of_all _ fun ω ↦ Real.norm_eq_abs _)
    have hmean_eq : ∫ ω, |A i j ω| ∂μ = μ₀ :=
      ((hiid i j).comp continuous_abs.measurable).integral_eq
    dsimp only [Y]
    rw [integral_sub hint (integrable_const μ₀), hmean_eq, integral_const, probReal_univ,
      one_smul, sub_self]
  have hY_mom_le : ∀ i j, ∫ ω, |Y i j ω| ^ (2 * α) ∂μ ≤ 2 ^ (2 * α) * M₀ := fun i j ↦ by
    have hA_int : Integrable (fun ω ↦ |A i j ω| ^ (2 * α)) μ :=
      integrable_abs_rpow_of_memLp h2α0 (hA_Lp i j)
    have hA0_int : Integrable (fun ω ↦ |A 0 0 ω| ^ (2 * α)) μ :=
      integrable_abs_rpow_of_memLp h2α0 hmom
    have hA0_L1 : Integrable (fun ω ↦ |A 0 0 ω|) μ :=
      (hmom.integrable h1le_2α).norm.congr (ae_of_all _ fun ω ↦ Real.norm_eq_abs _)
    have hjen : μ₀ ^ (2 * α) ≤ M₀ :=
      rpow_integral_le_integral_rpow (by linarith : 1 ≤ 2 * α)
        (ae_of_all _ fun _ ↦ abs_nonneg _) hA0_L1 hA0_int
    have hpt : ∀ ω, |Y i j ω| ^ (2 * α) ≤
        2 ^ (2 * α - 1) * (|A i j ω| ^ (2 * α) + μ₀ ^ (2 * α)) := fun ω ↦ by
      have hle : |Y i j ω| ≤ |A i j ω| + μ₀ := by
        dsimp only [Y]
        exact (abs_sub _ _).trans (by rw [abs_abs, abs_of_nonneg hμ₀_nn])
      exact (Real.rpow_le_rpow (abs_nonneg _) hle h2α0.le).trans
        (add_rpow_le_two_rpow_mul (by linarith) (abs_nonneg _) hμ₀_nn)
    have hdom_int : Integrable (fun ω ↦ |A i j ω| ^ (2 * α) + μ₀ ^ (2 * α)) μ :=
      hA_int.add (integrable_const _)
    have h1 := integral_mono (integrable_abs_rpow_of_memLp h2α0 (hY_Lp i j))
      (hdom_int.const_mul _) hpt
    rw [integral_const_mul, integral_add hA_int (integrable_const _),
      identDistrib_integral_abs_rpow (hiid i j) (2 * α), integral_const, probReal_univ,
      one_smul] at h1
    have h2pow : (2 : ℝ) ^ (2 * α - 1) * 2 = 2 ^ (2 * α) := by
      rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
    calc ∫ ω, |Y i j ω| ^ (2 * α) ∂μ
        ≤ 2 ^ (2 * α - 1) * (M₀ + M₀) :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 2 ^ (2 * α) * M₀ := by rw [show M₀ + M₀ = 2 * M₀ by ring, ← mul_assoc, h2pow]
  obtain ⟨C_m, hCm_pos, hCm⟩ := hmO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hCm
  set K : ℝ := rosenthalMomentConst (2 * α) * (2 ^ (2 * α) * M₀) / ε ^ (2 * α)
  have hK_nn : 0 ≤ K := div_nonneg
    (mul_nonneg (rosenthalMomentConst_nonneg h2α2) (by positivity))
    (Real.rpow_pos_of_pos hε _).le
  have htend_rhs : Filter.Tendsto
      (fun k ↦ K * C_m * (n k : ℝ) ^ (-(α - 1))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp
        (tendsto_natCast_atTop_atTop.comp hn_top)).const_mul (K * C_m)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htend_rhs
  filter_upwards [hm_top.eventually_ge_atTop 1, hn_top.eventually_ge_atTop 1, hCm]
    with k hmk hnk hmnk
  have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hnk
  have hmnk' : (m k : ℝ) ≤ C_m * (n k : ℝ) := by
    simpa only [Real.norm_natCast] using hmnk
  have hsub : {ω : Ω |
      ε ≤ |(n k : ℝ)⁻¹ * ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ - μ₀|} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin (m k))),
        {ω : Ω | ε * (n k : ℝ) ≤ |∑ j : Fin (n k), Y i.1 j.1 ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
    by_contra! hall
    rw [linfty_opNorm_eq_sup'_sum_abs hmk] at hω
    set hne := Finset.univ_nonempty_iff.mpr ⟨(⟨0, hmk⟩ : Fin (m k))⟩
    have hsum_eq : ∀ i : Fin (m k),
        (∑ j : Fin (n k), |submatrixFin (fun a b ↦ A a b ω) (m k) (n k) i j|) =
          (n k : ℝ) * μ₀ + ∑ j : Fin (n k), Y i.1 j.1 ω := fun i ↦ by
      simp only [submatrixFin_apply, Y, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsup_lt : Finset.univ.sup' hne
        (fun i ↦ ∑ j : Fin (n k), |submatrixFin (fun a b ↦ A a b ω) (m k) (n k) i j|) <
          (n k : ℝ) * (μ₀ + ε) := by
      rw [Finset.sup'_lt_iff]
      intro i _
      rw [hsum_eq i]
      linarith [(abs_lt.mp (hall i)).2]
    have hgt_sup : (n k : ℝ) * (μ₀ - ε) < Finset.univ.sup' hne
        (fun i ↦ ∑ j : Fin (n k), |submatrixFin (fun a b ↦ A a b ω) (m k) (n k) i j|) := by
      refine lt_of_lt_of_le ?_ (Finset.le_sup'
        (fun i : Fin (m k) ↦ ∑ j : Fin (n k),
          |submatrixFin (fun a b ↦ A a b ω) (m k) (n k) i j|)
        (Finset.mem_univ ⟨0, hmk⟩))
      rw [hsum_eq ⟨0, hmk⟩]
      linarith [(abs_lt.mp (hall ⟨0, hmk⟩)).1]
    have hdiv1 : (n k : ℝ)⁻¹ * Finset.univ.sup' hne
        (fun i ↦ ∑ j : Fin (n k), |submatrixFin (fun a b ↦ A a b ω) (m k) (n k) i j|) - μ₀ <
          ε := by
      have := mul_lt_mul_of_pos_left hsup_lt (inv_pos.mpr hnk_pos)
      rw [inv_mul_cancel_left₀ hnk_pos.ne'] at this
      linarith
    have hdiv2 : -ε < (n k : ℝ)⁻¹ * Finset.univ.sup' hne
        (fun i ↦ ∑ j : Fin (n k), |submatrixFin (fun a b ↦ A a b ω) (m k) (n k) i j|) -
          μ₀ := by
      have := mul_lt_mul_of_pos_left hgt_sup (inv_pos.mpr hnk_pos)
      rw [inv_mul_cancel_left₀ hnk_pos.ne'] at this
      linarith
    exact hω.not_gt (abs_lt.mpr ⟨hdiv2, hdiv1⟩)
  have hrow_prob : ∀ i : Fin (m k),
      μ.real {ω : Ω | ε * (n k : ℝ) ≤ |∑ j : Fin (n k), Y i.1 j.1 ω|} ≤
        K * (n k : ℝ) ^ (-α) := fun i ↦ by
    have hrow_indep : iIndepFun (fun j : Fin (n k) ↦ Y i.1 j.1) μ :=
      (hindep.precomp (g := fun j : Fin (n k) ↦ (i.1, j.1))
        fun j₁ j₂ h ↦ Fin.ext (Prod.mk.inj h).2).comp
        (fun _ x ↦ |x| - μ₀) (fun _ ↦ continuous_abs.measurable.sub measurable_const)
    have hros := integral_abs_sum_rpow_le_card_rpow_sum hnk h2α2 hrow_indep
      (fun j ↦ hY_mean i.1 j.1) (fun j ↦ hY_Lp i.1 j.1)
    have hsum_int : Integrable (fun ω ↦ |∑ j : Fin (n k), Y i.1 j.1 ω| ^ (2 * α)) μ :=
      integrable_abs_rpow_of_memLp h2α0 (memLp_finsetSum Finset.univ fun j _ ↦ hY_Lp i.1 j.1)
    have hεn_pos : 0 < ε * (n k : ℝ) := mul_pos hε hnk_pos
    have hεn_rpow_pos : 0 < (ε * (n k : ℝ)) ^ (2 * α) := Real.rpow_pos_of_pos hεn_pos _
    have hset : {ω : Ω | ε * (n k : ℝ) ≤ |∑ j : Fin (n k), Y i.1 j.1 ω|} =
        {ω : Ω | (ε * (n k : ℝ)) ^ (2 * α) ≤ |∑ j : Fin (n k), Y i.1 j.1 ω| ^ (2 * α)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.rpow_le_rpow_iff hεn_pos.le (abs_nonneg _) h2α0]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) (2 * α))
      hsum_int ((ε * (n k : ℝ)) ^ (2 * α))
    have hmom_sum : rosenthalMomentConst (2 * α) * (n k : ℝ) ^ ((2 * α) / 2 - 1) *
          (∑ j : Fin (n k), ∫ ω, |Y i.1 j.1 ω| ^ (2 * α) ∂μ) ≤
        rosenthalMomentConst (2 * α) * (2 ^ (2 * α) * M₀) * (n k : ℝ) ^ α := by
      have h1 : ∑ j : Fin (n k), ∫ ω, |Y i.1 j.1 ω| ^ (2 * α) ∂μ ≤
          (n k : ℝ) * (2 ^ (2 * α) * M₀) := by
        simpa using Finset.sum_le_card_nsmul Finset.univ
          (fun j : Fin (n k) ↦ ∫ ω, |Y i.1 j.1 ω| ^ (2 * α) ∂μ) (2 ^ (2 * α) * M₀)
          fun j _ ↦ hY_mom_le i.1 j.1
      have hn_exp : (n k : ℝ) ^ ((2 * α) / 2 - 1) * (n k : ℝ) = (n k : ℝ) ^ α := by
        rw [← Real.rpow_add_one hnk_pos.ne']
        congr 1; ring
      calc rosenthalMomentConst (2 * α) * (n k : ℝ) ^ ((2 * α) / 2 - 1) *
              (∑ j : Fin (n k), ∫ ω, |Y i.1 j.1 ω| ^ (2 * α) ∂μ)
          ≤ rosenthalMomentConst (2 * α) * (n k : ℝ) ^ ((2 * α) / 2 - 1) *
              ((n k : ℝ) * (2 ^ (2 * α) * M₀)) :=
            mul_le_mul_of_nonneg_left h1
              (mul_nonneg (rosenthalMomentConst_nonneg h2α2) (by positivity))
        _ = rosenthalMomentConst (2 * α) * (2 ^ (2 * α) * M₀) *
              ((n k : ℝ) ^ ((2 * α) / 2 - 1) * (n k : ℝ)) := by ring
        _ = rosenthalMomentConst (2 * α) * (2 ^ (2 * α) * M₀) * (n k : ℝ) ^ α := by rw [hn_exp]
    rw [hset]
    refine ((le_div_iff₀' hεn_rpow_pos).mpr (hmarkov.trans (hros.trans hmom_sum))).trans_eq ?_
    dsimp only [K]
    rw [Real.mul_rpow hε.le hnk_pos.le, div_mul_eq_div_div, ← div_mul_eq_mul_div,
      div_eq_mul_inv _ ((n k : ℝ) ^ (2 * α)), ← Real.rpow_neg hnk_pos.le,
      mul_assoc, ← Real.rpow_add hnk_pos]
    congr 2; ring
  calc μ.real {ω |
        ε ≤ |(n k : ℝ)⁻¹ * ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ - μ₀|}
      ≤ μ.real (⋃ i ∈ (Finset.univ : Finset (Fin (m k))),
          {ω : Ω | ε * (n k : ℝ) ≤ |∑ j : Fin (n k), Y i.1 j.1 ω|}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i : Fin (m k),
          μ.real {ω : Ω | ε * (n k : ℝ) ≤ |∑ j : Fin (n k), Y i.1 j.1 ω|} :=
        measureReal_biUnion_finset_le Finset.univ _
    _ ≤ (m k : ℝ) * (K * (n k : ℝ) ^ (-α)) := by
        calc ∑ i : Fin (m k), μ.real {ω : Ω | ε * (n k : ℝ) ≤ |∑ j : Fin (n k), Y i.1 j.1 ω|}
            ≤ (Finset.univ : Finset (Fin (m k))).card • (K * (n k : ℝ) ^ (-α)) :=
              Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ hrow_prob i
          _ = (m k : ℝ) * (K * (n k : ℝ) ^ (-α)) := by simp
    _ ≤ (C_m * (n k : ℝ)) * (K * (n k : ℝ) ^ (-α)) :=
        mul_le_mul_of_nonneg_right hmnk' (mul_nonneg hK_nn (Real.rpow_nonneg hnk_pos.le _))
    _ = K * C_m * ((n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-α)) := by
        rw [Real.rpow_one]; ring
    _ = K * C_m * (n k : ℝ) ^ (-(α - 1)) := by
        rw [← Real.rpow_add hnk_pos]
        congr 2; ring

/-- `MeasureTheory.TendstoInMeasure` formulation of single-matrix $\ell^\infty \to \ell^\infty$
operator norm convergence in probability as $m_k, n_k \to \infty$ with $m_k = O(n_k)$. -/
theorem tendstoInMeasure_one_matrix_linfty_opNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → ℕ → Ω → ℝ} {α : ℝ} (hα : 1 < α)
    (hindep : iIndepFun (Function.uncurry A) μ)
    (hiid : ∀ i j, IdentDistrib (A i j) (A 0 0) μ μ)
    (hmom : MemLp (A 0 0) (ENNReal.ofReal (2 * α)) μ)
    {m n : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hmO : (fun k ↦ (m k : ℝ)) =O[Filter.atTop] (fun k ↦ (n k : ℝ))) :
    TendstoInMeasure μ
      (fun k ω ↦ (n k : ℝ)⁻¹ * ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖)
      Filter.atTop (fun _ ↦ ∫ ω', |A 0 0 ω'| ∂μ) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  simpa only [Real.dist_eq] using
    tendsto_one_matrix_linfty_opNorm_inProb hα hindep hiid hmom hm_top hn_top hmO hε

end OneMatrix

/-! ### 2. Entry Moments and Exact Variance Identity for Matrix Products -/

section EntryMoments

/-- Moment upper bound of order $2\alpha$ ($\alpha \ge 1/2$) for entries of the rectangular random
matrix product `randomMatrixProd` of `p ≥ 1` independent matrices with i.i.d.
centered entries in $L^{2\alpha}$. -/
theorem exists_const_moment_randomMatrixProd_entry
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : (1 : ℝ) / 2 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ),
        iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ →
        (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) →
        (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) →
        (∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) →
        ∀ (i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩)) (j : Fin (dims ⟨p, Nat.lt_succ_self p⟩)),
          MemLp (fun ω ↦ randomMatrixProd A dims ω i j) (ENNReal.ofReal (2 * α)) μ ∧
          ∫ ω, |randomMatrixProd A dims ω i j| ^ (2 * α) ∂μ ≤
            C * (∏ r : Fin (p - 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (max α 1) *
              ∏ r : Fin p, ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨K, hK0, hK⟩ := single_step_linear_rpow_le hα
  have h2α0 : 0 < 2 * α := by linarith
  induction q with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro Ω _ μ _ A dims _ hiid _ hmom i j
    have hprod0 : (∏ r : Fin (1 + 0 - 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) = 1 :=
      Finset.prod_eq_one fun r _ ↦ Fin.elim0 r
    have hprod1 : (∏ r : Fin (1 + 0), ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ) =
        ∫ ω, |A 0 0 0 ω| ^ (2 * α) ∂μ := Fin.prod_univ_one _
    rw [hprod0, Real.one_rpow, mul_one, one_mul, hprod1]
    simp only [randomMatrixProd_one, Matrix.of_apply]
    exact ⟨(hiid 0 i.1 j.1).symm.memLp_snd (hmom 0),
      (identDistrib_integral_abs_rpow (hiid 0 i.1 j.1) (2 * α)).le⟩
  | succ q ih =>
    obtain ⟨C', hC'0, hC'⟩ := ih (Nat.succ_pos q)
    refine ⟨K * C', mul_nonneg hK0 hC'0, ?_⟩
    intro Ω _ μ _ A dims hindep hiid hmean hmom i j
    let A' := prefixArray A
    let dims' := prefixDims dims
    let r_last : Fin (q + 2) := ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
    let d : ℕ := dims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩
    have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ :=
      fun r a b ↦ ((hiid r a b).symm.memLp_snd (hmom r)).aemeasurable
    have hindep' := iIndepFun_init_of_succ hindep
    have hih : ∀ k : Fin d,
        MemLp (fun ω ↦ randomMatrixProd A' dims' ω i k) (ENNReal.ofReal (2 * α)) μ ∧
        ∫ ω, |randomMatrixProd A' dims' ω i k| ^ (2 * α) ∂μ ≤
          C' * (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (max α 1) *
            ∏ r : Fin (q + 1), ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ :=
      fun k ↦ hC' A' dims' hindep' (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _)
        (fun r ↦ hmom _) i k
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have hzero : (fun ω ↦ randomMatrixProd A dims ω i j) = fun _ ↦ 0 := by
        ext ω
        rw [randomMatrixProd_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (hd0 ▸ k)
      refine ⟨MemLp.zero.ae_eq (ae_of_all _ fun ω ↦ (congrFun hzero ω).symm), ?_⟩
      have hint0 : ∫ ω, |randomMatrixProd A dims ω i j| ^ (2 * α) ∂μ = 0 := by
        rw [integral_congr_ae (ae_of_all _ fun ω ↦ by
          rw [congrFun hzero ω, abs_zero, Real.zero_rpow h2α0.ne']), integral_zero]
      rw [hint0]
      exact mul_nonneg (mul_nonneg (mul_nonneg hK0 hC'0)
        (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _))
        (Finset.prod_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    · let P' := randomMatrixProd A' dims'
      let B_mat := lastSliceMat A dims
      have hind_split := indepFun_randomMatrixProd_init_last dims hindep hA_ae
      have hP'_ae : AEMeasurable P' μ :=
        aemeasurable_randomMatrixProd (A := A') dims' fun r a b ↦ hA_ae _ a b
      have hB_ae := aemeasurable_matrix_of (m := d)
        (n := dims ⟨q + 2, Nat.lt_succ_self (q + 2)⟩) (hA_ae r_last)
      let F : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (q + 2)⟩)) (Fin d) ℝ →
          Matrix (Fin d) (Fin (dims ⟨q + 2, Nat.lt_succ_self (q + 2)⟩)) ℝ → ℝ :=
        fun M b ↦ |∑ k : Fin d, M i k * b k j| ^ (2 * α)
      have hF_meas : Measurable (Function.uncurry F) := by
        refine ((continuous_abs.measurable).comp ?_).pow_const (2 * α)
        exact Finset.measurable_sum Finset.univ fun k _ ↦
          (measurable_fst.eval_matrix).mul (measurable_snd.eval_matrix)
      let M_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (2 * α) ∂μ
      let G : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (q + 2)⟩)) (Fin d) ℝ → ℝ :=
        fun M ↦ K * (d : ℝ) ^ (max α 1 - 1) * (∑ k : Fin d, |M i k| ^ (2 * α)) * M_last
      have hG_int : Integrable (fun ω ↦ G (P' ω)) μ :=
        ((integrable_finsetSum Finset.univ fun k _ ↦
          integrable_abs_rpow_of_memLp h2α0 (hih k).1).const_mul _).mul_const M_last
      have hB_col_indep := iIndepFun_slice_col (d := d) hindep r_last j.1
      have hB_col_iid : ∀ k : Fin d, IdentDistrib (A r_last k.1 j.1)
          (A r_last (⟨0, hd_pos⟩ : Fin d).1 j.1) μ μ :=
        fun k ↦ (hiid r_last k.1 j.1).trans (hiid r_last 0 j.1).symm
      have hB0_mean : ∫ ω, A r_last (⟨0, hd_pos⟩ : Fin d).1 j.1 ω ∂μ = 0 :=
        (hiid r_last 0 j.1).integral_eq.trans (hmean r_last)
      have hB0_Lp : MemLp (A r_last (⟨0, hd_pos⟩ : Fin d).1 j.1) (ENNReal.ofReal (2 * α)) μ :=
        (hiid r_last 0 j.1).symm.memLp_snd (hmom r_last)
      have hB0_mom : ∫ ω, |A r_last (⟨0, hd_pos⟩ : Fin d).1 j.1 ω| ^ (2 * α) ∂μ = M_last :=
        identDistrib_integral_abs_rpow (hiid r_last 0 j.1) (2 * α)
      have hcond : ∀ M, Integrable (fun ω ↦ F M (B_mat ω)) μ ∧
          ∫ ω, F M (B_mat ω) ∂μ ≤ G M := fun M ↦ by
        obtain ⟨hint, hle⟩ := hK hd_pos (fun k ↦ M i k) (fun k ↦ A r_last k.1 j.1)
          hB_col_indep hB_col_iid hB0_mean hB0_Lp
        rw [hB0_mom] at hle
        exact ⟨hint, hle⟩
      obtain ⟨hFG_int, hFG_le⟩ := indepFun_integral_le_of_cond hind_split hP'_ae hB_ae
        hF_meas (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hG_int
        (fun M ↦ (hcond M).1) (fun M ↦ (hcond M).2)
      have hP_eq : (fun ω ↦ |randomMatrixProd A dims ω i j| ^ (2 * α)) =
          fun ω ↦ F (P' ω) (B_mat ω) := by
        ext ω
        rw [randomMatrixProd_succ (A := A) (dims := dims)]
        rfl
      rw [← hP_eq] at hFG_int hFG_le
      refine ⟨memLp_of_integrable_abs_rpow h2α0
        (aemeasurable_randomMatrixProd_apply dims hA_ae i j) hFG_int, ?_⟩
      have hG_eval : ∫ ω, G (P' ω) ∂μ =
          K * (d : ℝ) ^ (max α 1 - 1) *
            (∑ k : Fin d, ∫ ω, |P' ω i k| ^ (2 * α) ∂μ) * M_last := by
        dsimp only [G]
        rw [integral_mul_const, integral_const_mul, integral_finsetSum Finset.univ
          fun k _ ↦ integrable_abs_rpow_of_memLp h2α0 (hih k).1]
      set B_ih : ℝ := C' * (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (max α 1) *
        ∏ r : Fin (q + 1), ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ
      have hsum_ih : ∑ k : Fin d, ∫ ω, |P' ω i k| ^ (2 * α) ∂μ ≤ (d : ℝ) * B_ih := by
        calc ∑ k : Fin d, ∫ ω, |P' ω i k| ^ (2 * α) ∂μ
            ≤ (Finset.univ : Finset (Fin d)).card • B_ih :=
              Finset.sum_le_card_nsmul Finset.univ _ B_ih fun k _ ↦ (hih k).2
          _ = (d : ℝ) * B_ih := by simp
      have hd_pos_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have hd_pow : (d : ℝ) ^ (max α 1 - 1) * (d : ℝ) = (d : ℝ) ^ (max α 1) := by
        rw [← Real.rpow_add_one hd_pos_real.ne', sub_add_cancel]
      have hprod_dims : (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (max α 1) *
            (d : ℝ) ^ (max α 1) =
          (∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (max α 1) := by
        rw [← Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hd_pos_real.le]
        symm
        rw [Fin.prod_univ_castSucc]
        rfl
      have hprod_mom : (∏ r : Fin (q + 1), ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ) * M_last =
          ∏ r : Fin (q + 2), ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ := by
        symm
        rw [Fin.prod_univ_castSucc]
        rfl
      have hM_last_nn : 0 ≤ M_last :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      calc ∫ ω, |randomMatrixProd A dims ω i j| ^ (2 * α) ∂μ
          ≤ K * (d : ℝ) ^ (max α 1 - 1) *
              (∑ k : Fin d, ∫ ω, |P' ω i k| ^ (2 * α) ∂μ) * M_last :=
            hFG_le.trans_eq hG_eval
        _ ≤ K * (d : ℝ) ^ (max α 1 - 1) * ((d : ℝ) * B_ih) * M_last :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_ih (by positivity)) hM_last_nn
        _ = (K * C') *
              ((∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (max α 1) *
                ((d : ℝ) ^ (max α 1 - 1) * (d : ℝ))) *
              ((∏ r : Fin (q + 1), ∫ ω, |A' r 0 0 ω| ^ (2 * α) ∂μ) * M_last) := by
            dsimp only [B_ih]; ring
        _ = K * C' * (∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (max α 1) *
              ∏ r : Fin (q + 2), ∫ ω, |A r 0 0 ω| ^ (2 * α) ∂μ := by
            rw [hd_pow, hprod_dims, hprod_mom]

/-- Exact second-moment / variance identity for entries of `randomMatrixProd` of
`p ≥ 1` independent matrices with i.i.d. centered entries in $L^2$. -/
theorem integral_sq_randomMatrixProd_entry
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hmom2 : ∀ r, MemLp (A r 0 0) 2 μ)
    (i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩)) (j : Fin (dims ⟨p, Nat.lt_succ_self p⟩)) :
    ∫ ω, (randomMatrixProd A dims ω i j) ^ 2 ∂μ =
      (∏ r : Fin (p - 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) *
        ∏ r : Fin p, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction q with
  | zero =>
    have hprod0 : (∏ r : Fin (1 + 0 - 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) = 1 :=
      Finset.prod_eq_one fun r _ ↦ Fin.elim0 r
    have hprod1 : (∏ r : Fin (1 + 0), ∫ ω, (A r 0 0 ω) ^ 2 ∂μ) =
        ∫ ω, (A 0 0 0 ω) ^ 2 ∂μ := Fin.prod_univ_one _
    rw [hprod0, one_mul, hprod1]
    simp only [randomMatrixProd_one, Matrix.of_apply]
    exact (hiid 0 i.1 j.1).sq.integral_eq
  | succ q ih =>
    let A' := prefixArray A
    let dims' := prefixDims dims
    let r_last : Fin (q + 2) := ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
    let d : ℕ := dims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩
    have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ :=
      fun r a b ↦ ((hiid r a b).symm.memLp_snd (hmom2 r)).aemeasurable
    have hindep' := iIndepFun_init_of_succ hindep
    obtain ⟨_, _, hmom_entry⟩ :=
      exists_const_moment_randomMatrixProd_entry (Nat.succ_pos q) (α := 1) (by norm_num)
    have hP'_L2 : ∀ k : Fin d, MemLp (fun ω ↦ randomMatrixProd A' dims' ω i k) 2 μ := fun k ↦ by
      have h := (hmom_entry A' dims' hindep' (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _)
        (fun r ↦ by simpa using hmom2 _) i k).1
      simpa using h
    let P' := randomMatrixProd A' dims'
    let B_mat := lastSliceMat A dims
    have hind_split := indepFun_randomMatrixProd_init_last dims hindep hA_ae
    have hP'_ae : AEMeasurable P' μ :=
      aemeasurable_randomMatrixProd (A := A') dims' fun r a b ↦ hA_ae _ a b
    have hB_ae := aemeasurable_matrix_of (m := d)
      (n := dims ⟨q + 2, Nat.lt_succ_self (q + 2)⟩) (hA_ae r_last)
    let v_last : ℝ := ∫ ω, (A r_last 0 0 ω) ^ 2 ∂μ
    let F : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (q + 2)⟩)) (Fin d) ℝ →
        Matrix (Fin d) (Fin (dims ⟨q + 2, Nat.lt_succ_self (q + 2)⟩)) ℝ → ℝ :=
      fun M b ↦ (∑ k : Fin d, M i k * b k j) ^ 2
    have hF_meas : Measurable (Function.uncurry F) :=
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_fst.eval_matrix).mul (measurable_snd.eval_matrix)).pow_const (2 : ℕ)
    let G : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (q + 2)⟩)) (Fin d) ℝ → ℝ :=
      fun M ↦ (∑ k : Fin d, (M i k) ^ 2) * v_last
    have hG_int : Integrable (fun ω ↦ G (P' ω)) μ :=
      (integrable_finsetSum Finset.univ fun k _ ↦ (hP'_L2 k).integrable_sq).mul_const v_last
    have hB_col_indep := iIndepFun_slice_col (d := d) hindep r_last j.1
    have hcond_int : ∀ M, Integrable (fun ω ↦ F M (B_mat ω)) μ := fun M ↦
      (memLp_finsetSum Finset.univ fun k _ ↦
        ((hiid r_last k.1 j.1).symm.memLp_snd (hmom2 r_last)).const_mul (M i k)).integrable_sq
    have hcond_eq : ∀ M, ∫ ω, F M (B_mat ω) ∂μ = G M := fun M ↦ by
      have hindM : iIndepFun (fun k : Fin d ↦ fun ω ↦ M i k * A r_last k.1 j.1 ω) μ :=
        hB_col_indep.comp (fun k x ↦ M i k * x) fun _ ↦ measurable_const.mul measurable_id
      have hpyth := integral_sq_sum_of_iIndepFun Finset.univ hindM
        (fun k _ ↦ by
          rw [integral_const_mul, (hiid r_last k.1 j.1).integral_eq, hmean r_last, mul_zero])
        (fun k _ ↦ ((hiid r_last k.1 j.1).symm.memLp_snd (hmom2 r_last)).const_mul (M i k))
      dsimp only [F, G, B_mat, Matrix.of_apply]
      rw [hpyth, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : (fun ω ↦ (M i k * A r_last k.1 j.1 ω) ^ 2) =
          fun ω ↦ (M i k) ^ 2 * (A r_last k.1 j.1 ω) ^ 2 := by ext ω; ring
      rw [hmul, integral_const_mul, (hiid r_last k.1 j.1).sq.integral_eq]
    have heq := indepFun_integral_eq_of_cond hind_split hP'_ae hB_ae hF_meas
      (fun _ _ ↦ sq_nonneg _) hG_int hcond_int hcond_eq
    have hP_eq : (fun ω ↦ (randomMatrixProd A dims ω i j) ^ 2) =
        fun ω ↦ F (P' ω) (B_mat ω) := by
      ext ω
      rw [randomMatrixProd_succ (A := A) (dims := dims)]
      rfl
    rw [hP_eq, heq]
    dsimp only [G]
    rw [integral_mul_const, integral_finsetSum Finset.univ fun k _ ↦ (hP'_L2 k).integrable_sq]
    have hih_sum : (∑ k : Fin d, ∫ ω, (P' ω i k) ^ 2 ∂μ) =
        (d : ℝ) * ((∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) *
          ∏ r : Fin (q + 1), ∫ ω, (A' r 0 0 ω) ^ 2 ∂μ) := by
      have hterm : ∀ k : Fin d, ∫ ω, (P' ω i k) ^ 2 ∂μ =
          (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) *
            ∏ r : Fin (q + 1), ∫ ω, (A' r 0 0 ω) ^ 2 ∂μ :=
        fun k ↦ ih (Nat.succ_pos q) A' dims' hindep' (fun r a b ↦ hiid _ a b)
          (fun r ↦ hmean _) (fun r ↦ hmom2 _) i k
      simp [hterm]
    rw [hih_sum]
    have hprod_dims : (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) * (d : ℝ) =
        ∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ) := by
      symm
      rw [Fin.prod_univ_castSucc]
      rfl
    have hprod_mom : (∏ r : Fin (q + 1), ∫ ω, (A' r 0 0 ω) ^ 2 ∂μ) * v_last =
        ∏ r : Fin (q + 2), ∫ ω, (A r 0 0 ω) ^ 2 ∂μ := by
      symm
      rw [Fin.prod_univ_castSucc]
      rfl
    calc (d : ℝ) * ((∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) *
            ∏ r : Fin (q + 1), ∫ ω, (A' r 0 0 ω) ^ 2 ∂μ) * v_last
        = ((∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) * (d : ℝ)) *
            ((∏ r : Fin (q + 1), ∫ ω, (A' r 0 0 ω) ^ 2 ∂μ) * v_last) := by ring
      _ = (∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) *
            ∏ r : Fin (q + 2), ∫ ω, (A r 0 0 ω) ^ 2 ∂μ := by
          rw [hprod_dims, hprod_mom]

end EntryMoments

/-! ### 3. Row Variance Concentration for Random Matrix Products -/

section RowVarianceConcentration

private lemma cond_concentration_sum_rpow_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α γ : ℝ} (hα : 1 ≤ α) (hγ : 2 ≤ γ)
    {d m_last : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m_last)
    (a : Fin d → ℝ) (B : Fin d → Fin m_last → Ω → ℝ)
    (hB_indep : iIndepFun (Function.uncurry B) μ)
    (hB_mean : ∀ j k, ∫ ω, B j k ω ∂μ = 0)
    (hB_iid : ∀ j k, IdentDistrib (B j k) (B ⟨0, hd⟩ ⟨0, hm⟩) μ μ)
    (hB_Lp : MemLp (B ⟨0, hd⟩ ⟨0, hm⟩) (ENNReal.ofReal (2 * α * γ)) μ)
    {K₂ : ℝ} (hK₂ : ∀ {m n : ℕ} (a' : Fin m → Fin n → ℝ) (B' : Fin m → Fin n → Ω → ℝ),
      iIndepFun (Function.uncurry B') μ →
      (∀ j k, ∫ ω, B' j k ω ∂μ = 0) →
      (∀ j k, MemLp (B' j k) (ENNReal.ofReal (2 * α * γ)) μ) →
      ∫ ω, |(∑ k : Fin n, |∑ j : Fin m, a' j k * B' j k ω| ^ γ) -
          ∫ ω', (∑ k : Fin n, |∑ j : Fin m, a' j k * B' j k ω'| ^ γ) ∂μ| ^ (2 * α) ∂μ ≤
        K₂ * (m : ℝ) ^ (α * γ - 1) * (n : ℝ) ^ (α - 1) *
          ∑ j : Fin m, ∑ k : Fin n, |a' j k| ^ (2 * α * γ) * ∫ ω, |B' j k ω| ^ (2 * α * γ) ∂μ)
    (E₀ : ℝ) (hE₀ : ∀ k : Fin m_last, ∫ ω, |∑ j : Fin d, a j * B j k ω| ^ γ ∂μ = E₀) :
    ∫ ω, |∑ k : Fin m_last, (|∑ j : Fin d, a j * B j k ω| ^ γ - E₀)| ^ (2 * α) ∂μ ≤
      K₂ * (d : ℝ) ^ (α * γ - 1) * (m_last : ℝ) ^ α *
        (∑ j : Fin d, |a j| ^ (2 * α * γ)) * ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (2 * α * γ) ∂μ := by
  have hγ0 : 0 < γ := by linarith
  have hB_all : ∀ j k, MemLp (B j k) (ENNReal.ofReal (2 * α * γ)) μ :=
    fun j k ↦ (hB_iid j k).symm.memLp_snd hB_Lp
  have hterm_int : ∀ k : Fin m_last, Integrable (fun ω ↦ |∑ j : Fin d, a j * B j k ω| ^ γ) μ :=
    fun k ↦ integrable_abs_rpow_of_memLp hγ0
      ((memLp_finsetSum Finset.univ fun j _ ↦ (hB_all j k).const_mul (a j)).mono_exponent
        (ENNReal.ofReal_le_ofReal (by nlinarith)))
  have hX_mean : ∫ ω', (∑ k : Fin m_last, |∑ j : Fin d, a j * B j k ω'| ^ γ) ∂μ =
      (m_last : ℝ) * E₀ := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    simp_rw [hE₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLHS : (fun ω ↦ |∑ k : Fin m_last, (|∑ j : Fin d, a j * B j k ω| ^ γ - E₀)| ^ (2 * α)) =
      fun ω ↦ |(∑ k : Fin m_last, |∑ j : Fin d, a j * B j k ω| ^ γ) -
        ∫ ω', (∑ k : Fin m_last, |∑ j : Fin d, a j * B j k ω'| ^ γ) ∂μ| ^ (2 * α) := by
    ext ω
    rw [hX_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hconc := hK₂ (fun j _ ↦ a j) B hB_indep hB_mean hB_all
  have hrhs : (∑ j : Fin d, ∑ k : Fin m_last,
        |a j| ^ (2 * α * γ) * ∫ ω, |B j k ω| ^ (2 * α * γ) ∂μ) =
      (m_last : ℝ) * (∑ j : Fin d, |a j| ^ (2 * α * γ)) *
        ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (2 * α * γ) ∂μ := by
    have hm_eq : ∀ j k, ∫ ω, |B j k ω| ^ (2 * α * γ) ∂μ =
        ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (2 * α * γ) ∂μ :=
      fun j k ↦ identDistrib_integral_abs_rpow (hB_iid j k) (2 * α * γ)
    simp only [hm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hm_rpos : (0 : ℝ) < m_last := by exact_mod_cast hm
  have hm_pow : (m_last : ℝ) ^ (α - 1) * (m_last : ℝ) = (m_last : ℝ) ^ α := by
    rw [← Real.rpow_add_one hm_rpos.ne', sub_add_cancel]
  rw [hLHS]
  refine hconc.trans_eq ?_
  rw [hrhs]
  calc K₂ * (d : ℝ) ^ (α * γ - 1) * (m_last : ℝ) ^ (α - 1) *
          ((m_last : ℝ) * (∑ j : Fin d, |a j| ^ (2 * α * γ)) *
            ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (2 * α * γ) ∂μ)
      = K₂ * (d : ℝ) ^ (α * γ - 1) * ((m_last : ℝ) ^ (α - 1) * (m_last : ℝ)) *
          (∑ j : Fin d, |a j| ^ (2 * α * γ)) *
          ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (2 * α * γ) ∂μ := by ring
    _ = K₂ * (d : ℝ) ^ (α * γ - 1) * (m_last : ℝ) ^ α *
          (∑ j : Fin d, |a j| ^ (2 * α * γ)) *
          ∫ ω, |B ⟨0, hd⟩ ⟨0, hm⟩ ω| ^ (2 * α * γ) ∂μ := by rw [hm_pow]

private lemma row_sq_sum_sub_mean_base_le {α : ℝ} (hα : 1 ≤ α) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ} (hn : 1 ≤ n) (X : Fin n → Ω → ℝ),
        iIndepFun X μ →
        (∀ j, IdentDistrib (X j) (X ⟨0, hn⟩) μ μ) →
        MemLp (X ⟨0, hn⟩) (ENNReal.ofReal (4 * α)) μ →
        ∫ ω, |∑ j : Fin n, ((X j ω) ^ 2 - ∫ ω', (X j ω') ^ 2 ∂μ)| ^ (2 * α) ∂μ ≤
          K₁ * (n : ℝ) ^ α * ∫ ω, |X ⟨0, hn⟩ ω| ^ (4 * α) ∂μ := by
  have h4α0 : 0 < 4 * α := by linarith
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 ≤ 2 * α := by linarith
  have h2le_4α : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * α) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨rosenthalMomentConst (2 * α) * 2 ^ (2 * α),
    mul_nonneg (rosenthalMomentConst_nonneg h2α2) (by positivity), ?_⟩
  intro Ω _ μ _ n hn X hindep hiid hmom
  let M4 : ℝ := ∫ ω, |X ⟨0, hn⟩ ω| ^ (4 * α) ∂μ
  let m2 : ℝ := ∫ ω, (X ⟨0, hn⟩ ω) ^ 2 ∂μ
  have hm2_nn : 0 ≤ m2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hX_Lp : ∀ j : Fin n, MemLp (X j) (ENNReal.ofReal (4 * α)) μ :=
    fun j ↦ (hiid j).symm.memLp_snd hmom
  have hX_sq_Lp : ∀ j : Fin n, MemLp (fun ω ↦ (X j ω) ^ 2) (ENNReal.ofReal (2 * α)) μ :=
    fun j ↦ ((memLp_rpow_of_memLp_abs two_pos h4α0 (hX_Lp j)).ae_eq
      (ae_of_all _ fun ω ↦ by
        change |X j ω| ^ (2 : ℝ) = (X j ω) ^ 2
        rw [Real.rpow_two, sq_abs])).mono_exponent
      (ENNReal.ofReal_le_ofReal (by rw [show (4 * α) / 2 = 2 * α by ring]))
  let Z : Fin n → Ω → ℝ := fun j ω ↦ (X j ω) ^ 2 - m2
  have hZ_Lp : ∀ j : Fin n, MemLp (Z j) (ENNReal.ofReal (2 * α)) μ :=
    fun j ↦ (hX_sq_Lp j).sub (memLp_const m2)
  have hZ_indep : iIndepFun Z μ :=
    hindep.comp (fun _ (x : ℝ) ↦ x ^ 2 - m2)
      fun _ ↦ (measurable_id.pow_const 2).sub measurable_const
  have hX_sq_int : ∀ j : Fin n, Integrable (fun ω ↦ (X j ω) ^ 2) μ :=
    fun j ↦ ((hX_Lp j).mono_exponent h2le_4α).integrable_sq
  have hZ_mean : ∀ j : Fin n, ∫ ω, Z j ω ∂μ = 0 := fun j ↦ by
    dsimp only [Z]
    rw [integral_sub (hX_sq_int j) (integrable_const m2), (hiid j).sq.integral_eq,
      integral_const, probReal_univ, one_smul, sub_self]
  have hros := integral_abs_sum_rpow_le_card_rpow_sum hn h2α2 hZ_indep hZ_mean hZ_Lp
  have hZ_mom_le : ∀ j : Fin n, ∫ ω, |Z j ω| ^ (2 * α) ∂μ ≤ 2 ^ (2 * α) * M4 := fun j ↦ by
    have hX4_int : Integrable (fun ω ↦ |X j ω| ^ (4 * α)) μ :=
      integrable_abs_rpow_of_memLp h4α0 (hX_Lp j)
    have hjen : m2 ^ (2 * α) ≤ M4 := by
      have h := integral_sq_rpow_le_four (by linarith : (1 : ℝ) ≤ 2 * α)
        (by rw [show 2 * (2 * α) = 4 * α by ring]; exact hmom)
      rwa [show 2 * (2 * α) = 4 * α by ring] at h
    have hpt : ∀ ω, |Z j ω| ^ (2 * α) ≤
        2 ^ (2 * α - 1) * (|X j ω| ^ (4 * α) + m2 ^ (2 * α)) := fun ω ↦ by
      have habs : |Z j ω| ≤ (X j ω) ^ 2 + m2 := by
        dsimp only [Z]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hm2_nn])
      have hsq2 : ((X j ω) ^ 2) ^ (2 * α) = |X j ω| ^ (4 * α) := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        push_cast; ring_nf
      calc |Z j ω| ^ (2 * α)
          ≤ ((X j ω) ^ 2 + m2) ^ (2 * α) := Real.rpow_le_rpow (abs_nonneg _) habs h2α0.le
        _ ≤ 2 ^ (2 * α - 1) * (((X j ω) ^ 2) ^ (2 * α) + m2 ^ (2 * α)) :=
            add_rpow_le_two_rpow_mul (by linarith) (sq_nonneg _) hm2_nn
        _ = 2 ^ (2 * α - 1) * (|X j ω| ^ (4 * α) + m2 ^ (2 * α)) := by rw [hsq2]
    have hdom : Integrable (fun ω ↦ |X j ω| ^ (4 * α) + m2 ^ (2 * α)) μ :=
      hX4_int.add (integrable_const _)
    have h1 := integral_mono (integrable_abs_rpow_of_memLp h2α0 (hZ_Lp j)) (hdom.const_mul _) hpt
    rw [integral_const_mul, integral_add hX4_int (integrable_const _),
      identDistrib_integral_abs_rpow (hiid j) (4 * α), integral_const, probReal_univ,
      one_smul] at h1
    have h2pow : (2 : ℝ) ^ (2 * α - 1) * 2 = 2 ^ (2 * α) := by
      rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
    calc ∫ ω, |Z j ω| ^ (2 * α) ∂μ
        ≤ 2 ^ (2 * α - 1) * (M4 + M4) :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 2 ^ (2 * α) * M4 := by rw [show M4 + M4 = 2 * M4 by ring, ← mul_assoc, h2pow]
  have hLHS_eq : (fun ω ↦ |∑ j : Fin n, ((X j ω) ^ 2 - ∫ ω', (X j ω') ^ 2 ∂μ)| ^ (2 * α)) =
      fun ω ↦ |∑ j : Fin n, Z j ω| ^ (2 * α) := by
    ext ω; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hiid j).sq.integral_eq]
  have hsum_Z : ∑ j : Fin n, ∫ ω, |Z j ω| ^ (2 * α) ∂μ ≤ (n : ℝ) * (2 ^ (2 * α) * M4) := by
    calc ∑ j : Fin n, ∫ ω, |Z j ω| ^ (2 * α) ∂μ
        ≤ (Finset.univ : Finset (Fin n)).card • (2 ^ (2 * α) * M4) :=
          Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ hZ_mom_le j
      _ = (n : ℝ) * (2 ^ (2 * α) * M4) := by simp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_pow : (n : ℝ) ^ ((2 * α) / 2 - 1) * (n : ℝ) = (n : ℝ) ^ α := by
    rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
  rw [hLHS_eq]
  calc ∫ ω, |∑ j : Fin n, Z j ω| ^ (2 * α) ∂μ
      ≤ rosenthalMomentConst (2 * α) * (n : ℝ) ^ ((2 * α) / 2 - 1) *
          ∑ j : Fin n, ∫ ω, |Z j ω| ^ (2 * α) ∂μ := hros
    _ ≤ rosenthalMomentConst (2 * α) * (n : ℝ) ^ ((2 * α) / 2 - 1) *
          ((n : ℝ) * (2 ^ (2 * α) * M4)) :=
        mul_le_mul_of_nonneg_left hsum_Z
          (mul_nonneg (rosenthalMomentConst_nonneg h2α2) (by positivity))
    _ = rosenthalMomentConst (2 * α) * 2 ^ (2 * α) *
          ((n : ℝ) ^ ((2 * α) / 2 - 1) * (n : ℝ)) * M4 := by ring
    _ = rosenthalMomentConst (2 * α) * 2 ^ (2 * α) * (n : ℝ) ^ α * M4 := by rw [hn_pow]

/-- Moment concentration of order $2\alpha$ ($\alpha \ge 1$) for row sums of squared entries of
`randomMatrixProd` of `p ≥ 1` independent matrices with i.i.d. centered entries
in $L^{4\alpha}$. -/
theorem exists_const_concentration_row_sq_randomMatrixProd
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ),
        (∀ q, 1 ≤ dims q) →
        iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ →
        (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) →
        (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) →
        (∀ r, MemLp (A r 0 0) (ENNReal.ofReal (4 * α)) μ) →
        ∀ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩),
          let P := randomMatrixProd A dims
          ∫ ω, |∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩),
              ((P ω i j) ^ 2 - ∫ ω', (P ω' i j) ^ 2 ∂μ)| ^ (2 * α) ∂μ ≤
            C * (∏ r : Fin p, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
              (∑ r : Fin p, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) *
              ∏ r : Fin p, ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨K₁, hK₁0, hK₁⟩ := row_sq_sum_sub_mean_base_le hα
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_const_concentration_sum_rpow hα (by norm_num : (2 : ℝ) ≤ 2)
  have h4α0 : 0 < 4 * α := by linarith
  have h2α0 : 0 < 2 * α := by linarith
  have h2le_4α : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * α) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  induction q with
  | zero =>
    refine ⟨K₁, hK₁0, ?_⟩
    intro Ω _ μ _ A dims hdims hindep hiid _ hmom i P
    have hn1 : 1 ≤ dims ⟨1, Nat.lt_succ_self 1⟩ := hdims ⟨1, Nat.lt_succ_self 1⟩
    have hn1_pos : (0 : ℝ) < dims ⟨1, Nat.lt_succ_self 1⟩ := by exact_mod_cast hn1
    have hrow_indep : iIndepFun (fun j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩) ↦ A 0 i.1 j.1) μ :=
      hindep.precomp (g := fun j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩) ↦ (0, i.1, j.1))
        fun j₁ j₂ h ↦ Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).2
    have hrow_iid : ∀ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
        IdentDistrib (A 0 i.1 j.1) (A 0 i.1 (⟨0, hn1⟩ : Fin (dims ⟨1, Nat.lt_succ_self 1⟩)).1)
          μ μ :=
      fun j ↦ (hiid 0 i.1 j.1).trans (hiid 0 i.1 0).symm
    have h0_Lp : MemLp (A 0 i.1 (⟨0, hn1⟩ : Fin (dims ⟨1, Nat.lt_succ_self 1⟩)).1)
        (ENNReal.ofReal (4 * α)) μ :=
      (hiid 0 i.1 0).symm.memLp_snd (hmom 0)
    have hbound := hK₁ hn1 (fun j ↦ A 0 i.1 j.1) hrow_indep hrow_iid h0_Lp
    have h0_mom : ∫ ω, |A 0 i.1 (⟨0, hn1⟩ : Fin (dims ⟨1, Nat.lt_succ_self 1⟩)).1 ω| ^
          (4 * α) ∂μ = ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ :=
      identDistrib_integral_abs_rpow (hiid 0 i.1 0) (4 * α)
    have hprod_dims : (∏ r : Fin 1, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) =
        (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) := Fin.prod_univ_one _
    have hsum_dims : (∑ r : Fin 1, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) =
        (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ (-α) := Fin.sum_univ_one _
    have hprod_mom : (∏ r : Fin 1, ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ) =
        ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ := Fin.prod_univ_one _
    have hdim_exp : (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ (2 * α) *
          (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ (-α) =
        (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ α := by
      rw [← Real.rpow_add hn1_pos]; congr 1; ring
    have hP_eq : (fun ω ↦ |∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
          ((P ω i j) ^ 2 - ∫ ω', (P ω' i j) ^ 2 ∂μ)| ^ (2 * α)) =
        fun ω ↦ |∑ j : Fin (dims ⟨1, Nat.lt_succ_self 1⟩),
          ((A 0 i.1 j.1 ω) ^ 2 - ∫ ω', (A 0 i.1 j.1 ω') ^ 2 ∂μ)| ^ (2 * α) := by
      ext ω; simp [P]
    rw [hP_eq, hprod_dims, hsum_dims, hprod_mom]
    refine hbound.trans_eq ?_
    rw [h0_mom]
    calc K₁ * (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ α * ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ
        = K₁ * ((dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ (2 * α) *
            (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ (-α)) * ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ := by
          rw [hdim_exp]
      _ = K₁ * (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ (2 * α) *
            (dims ⟨1, Nat.lt_succ_self 1⟩ : ℝ) ^ (-α) * ∫ ω, |A 0 0 0 ω| ^ (4 * α) ∂μ := by
          ring
  | succ q ih =>
    obtain ⟨C', hC'0, hC'⟩ := ih (Nat.succ_pos q)
    obtain ⟨C_ent, hCent0, hCent⟩ :=
      exists_const_moment_randomMatrixProd_entry (p := q + 1) (Nat.succ_pos q) (α := 2 * α)
        (by linarith)
    let C : ℝ := 2 ^ (2 * α - 1) * max (K₂ * C_ent) C'
    refine ⟨C, mul_nonneg (by positivity) (le_max_of_le_right hC'0), ?_⟩
    intro Ω _ μ _ A dims hdims hindep hiid hmean hmom i P
    let p' : ℕ := q + 1
    let A' := prefixArray A
    let dims' := prefixDims dims
    let r_last : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
    let d : ℕ := dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
    let m_last : ℕ := dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
    have hd1 : 1 ≤ d := hdims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
    have hm_last1 : 1 ≤ m_last := hdims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hm_last_pos : (0 : ℝ) < m_last := by exact_mod_cast hm_last1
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
    let v_last : ℝ := ∫ ω, (A r_last 0 0 ω) ^ 2 ∂μ
    have hv_last_nn : 0 ≤ v_last := integral_nonneg fun _ ↦ sq_nonneg _
    let M4_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (4 * α) ∂μ
    have hM4_last_nn : 0 ≤ M4_last :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    let condMean : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩)) (Fin d) ℝ → ℝ :=
      fun M ↦ (m_last : ℝ) * v_last * ∑ k : Fin d, (M i k) ^ 2
    let globalMean : ℝ :=
      (m_last : ℝ) * v_last * ∑ k : Fin d, ∫ ω', (P' ω' i k) ^ 2 ∂μ
    have hprod_dims_pred : (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) * (d : ℝ) =
        ∏ r : Fin p', (dims ⟨r.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt r.2)⟩ : ℝ) := by
      symm; rw [Fin.prod_univ_castSucc]; rfl
    have hprod_dims_all : (∏ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
          (m_last : ℝ) =
        ∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) := by
      symm; rw [Fin.prod_univ_castSucc]; rfl
    have hprod_v_all : (∏ r : Fin p', ∫ ω', (A' r 0 0 ω') ^ 2 ∂μ) * v_last =
        ∏ r : Fin (p' + 1), ∫ ω', (A r 0 0 ω') ^ 2 ∂μ := by
      symm; rw [Fin.prod_univ_castSucc]; rfl
    have hprod_M4_all : (∏ r : Fin p', ∫ ω', |A' r 0 0 ω'| ^ (4 * α) ∂μ) * M4_last =
        ∏ r : Fin (p' + 1), ∫ ω', |A r 0 0 ω'| ^ (4 * α) ∂μ := by
      symm; rw [Fin.prod_univ_castSucc]; rfl
    have hmean_eq : ∀ l : Fin m_last, ∫ ω', (P ω' i l) ^ 2 ∂μ =
        v_last * ∑ k : Fin d, ∫ ω', (P' ω' i k) ^ 2 ∂μ := fun l ↦ by
      have h1 := integral_sq_randomMatrixProd_entry (p := p' + 1) (Nat.succ_pos p') A dims
        hindep hiid hmean (fun r ↦ (hmom r).mono_exponent h2le_4α) i l
      have hih_entry : ∀ k : Fin d, ∫ ω', (P' ω' i k) ^ 2 ∂μ =
          (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) *
            ∏ r : Fin p', ∫ ω', (A' r 0 0 ω') ^ 2 ∂μ := fun k ↦
        integral_sq_randomMatrixProd_entry (p := p') (Nat.succ_pos q) A' dims' hindep'
          (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _)
          (fun r ↦ (hmom _).mono_exponent h2le_4α) i k
      rw [h1]
      simp_rw [hih_entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) *
              ∏ r : Fin (p' + 1), ∫ ω', (A r 0 0 ω') ^ 2 ∂μ
          = ((∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) * (d : ℝ)) *
              ((∏ r : Fin p', ∫ ω', (A' r 0 0 ω') ^ 2 ∂μ) * v_last) := by
            rw [hprod_dims_pred, hprod_v_all]
        _ = v_last * ((d : ℝ) * ((∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) *
              ∏ r : Fin p', ∫ ω', (A' r 0 0 ω') ^ 2 ∂μ)) := by ring
    let T₁ : Ω → ℝ := fun ω ↦ ∑ l : Fin m_last, (P ω i l) ^ 2 - condMean (P' ω)
    let T₂ : Ω → ℝ := fun ω ↦ condMean (P' ω) - globalMean
    have hsplit_eq : ∀ ω,
        (∑ l : Fin m_last, ((P ω i l) ^ 2 - ∫ ω', (P ω' i l) ^ 2 ∂μ)) = T₁ ω + T₂ ω := fun ω ↦ by
      dsimp only [T₁, T₂, globalMean]
      simp_rw [Finset.sum_sub_distrib, hmean_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    let F : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩)) (Fin d) ℝ →
        Matrix (Fin d) (Fin m_last) ℝ → ℝ := fun M b ↦
      |∑ l : Fin m_last, ((∑ k : Fin d, M i k * b k l) ^ 2 - v_last * ∑ k : Fin d, (M i k) ^ 2)| ^
        (2 * α)
    have hF_meas : Measurable (Function.uncurry F) :=
      ((continuous_abs.measurable).comp (Finset.measurable_sum Finset.univ fun l _ ↦
        ((Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_fst.eval_matrix.mul measurable_snd.eval_matrix).pow_const 2).sub
          (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_fst.eval_matrix.pow_const 2)))).pow_const (2 * α)
    let G : Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩)) (Fin d) ℝ → ℝ := fun M ↦
      K₂ * (d : ℝ) ^ (2 * α - 1) * (m_last : ℝ) ^ α * (∑ k : Fin d, |M i k| ^ (4 * α)) * M4_last
    have hP'_4α_int : ∀ k : Fin d, Integrable (fun ω ↦ |P' ω i k| ^ (4 * α)) μ :=
      fun k ↦ integrable_abs_rpow_of_memLp h4α0 (hP'_ent k).1
    have hG_int : Integrable (fun ω ↦ G (P' ω)) μ :=
      ((integrable_finsetSum Finset.univ fun k _ ↦ hP'_4α_int k).const_mul _).mul_const M4_last
    have hB_indep := iIndepFun_slice_uncurry (d := d) (m_last := m_last) hindep r_last
    have hB_mean : ∀ (k : Fin d) (l : Fin m_last), ∫ ω, A r_last k.1 l.1 ω ∂μ = 0 :=
      fun k l ↦ (hiid r_last k.1 l.1).integral_eq.trans (hmean r_last)
    have hB_iid : ∀ (k : Fin d) (l : Fin m_last),
        IdentDistrib (A r_last k.1 l.1)
          (A r_last (⟨0, hd1⟩ : Fin d).1 (⟨0, hm_last1⟩ : Fin m_last).1) μ μ :=
      fun k l ↦ (hiid r_last k.1 l.1).trans (hiid r_last 0 0).symm
    have hB_4α : MemLp (A r_last (⟨0, hd1⟩ : Fin d).1 (⟨0, hm_last1⟩ : Fin m_last).1)
        (ENNReal.ofReal (2 * α * 2)) μ := by
      rw [show 2 * α * 2 = 4 * α by ring]
      exact (hiid r_last 0 0).symm.memLp_snd (hmom r_last)
    have hcond : ∀ M, Integrable (fun ω ↦ F M (B_mat ω)) μ ∧
        ∫ ω, F M (B_mat ω) ∂μ ≤ G M := fun M ↦ by
      let B_fin : Fin d → Fin m_last → Ω → ℝ := fun k l ω ↦ A r_last k.1 l.1 ω
      have hE₀ : ∀ l : Fin m_last,
          ∫ ω, |∑ k : Fin d, M i k * B_fin k l ω| ^ (2 : ℝ) ∂μ =
            v_last * ∑ k : Fin d, (M i k) ^ 2 := fun l ↦ by
        have hl_ind : iIndepFun (fun k : Fin d ↦ fun ω' ↦ M i k * B_fin k l ω') μ :=
          (hB_indep.precomp (g := fun k : Fin d ↦ (k, l))
            fun k₁ k₂ h ↦ (Prod.mk.inj h).1).comp
            (fun k x ↦ M i k * x) fun _ ↦ measurable_const.mul measurable_id
        have hl_L2 : ∀ k ∈ (Finset.univ : Finset (Fin d)),
            MemLp (fun ω' ↦ M i k * B_fin k l ω') 2 μ := fun k _ ↦
          ((hiid r_last k.1 l.1).symm.memLp_snd (hmom r_last)).mono_exponent h2le_4α
            |>.const_mul (M i k)
        have hpyth := integral_sq_sum_of_iIndepFun Finset.univ hl_ind
          (fun k _ ↦ by rw [integral_const_mul, hB_mean k l, mul_zero]) hl_L2
        have hcongr : ∫ ω', |∑ k : Fin d, M i k * B_fin k l ω'| ^ (2 : ℝ) ∂μ =
            ∫ ω', (∑ k : Fin d, M i k * B_fin k l ω') ^ 2 ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω' ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
        rw [hcongr, hpyth, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsq : (fun ω' ↦ (M i k * B_fin k l ω') ^ 2) =
            fun ω' ↦ (M i k) ^ 2 * (B_fin k l ω') ^ 2 := by ext ω'; ring
        rw [hsq, integral_const_mul, (hiid r_last k.1 l.1).sq.integral_eq]
        ring
      have hbound := cond_concentration_sum_rpow_bound hα (by norm_num : (2 : ℝ) ≤ 2) hd1 hm_last1
        (fun k ↦ M i k) B_fin hB_indep hB_mean hB_iid hB_4α (fun a' B' h1 h2 h3 ↦
          hK₂ a' B' h1 h2 h3) (v_last * ∑ k : Fin d, (M i k) ^ 2) hE₀
      have hF_eq : (fun ω ↦ F M (B_mat ω)) = fun ω ↦ |∑ l : Fin m_last,
          (|∑ k : Fin d, M i k * B_fin k l ω| ^ (2 : ℝ) - v_last * ∑ k : Fin d, (M i k) ^ 2)| ^
            (2 * α) := by
        ext ω
        dsimp only [F, B_mat, B_fin, Matrix.of_apply]
        congr 2
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Real.rpow_two, sq_abs]
      have hX_Lp : MemLp (fun ω ↦ ∑ l : Fin m_last,
            (|∑ k : Fin d, M i k * B_fin k l ω| ^ (2 : ℝ) - v_last * ∑ k : Fin d, (M i k) ^ 2))
          (ENNReal.ofReal (2 * α)) μ := by
        refine memLp_finsetSum Finset.univ fun l _ ↦ ?_
        have hlin : MemLp (fun ω ↦ ∑ k : Fin d, M i k * B_fin k l ω)
            (ENNReal.ofReal (4 * α)) μ :=
          memLp_finsetSum Finset.univ fun k _ ↦
            ((hiid r_last k.1 l.1).symm.memLp_snd (hmom r_last)).const_mul (M i k)
        have hpow := (memLp_rpow_of_memLp_abs two_pos h4α0 hlin).mono_exponent
          (ENNReal.ofReal_le_ofReal (by rw [show (4 * α) / 2 = 2 * α by ring]))
        exact (hpow.ae_eq (ae_of_all _ fun ω ↦ by
          change (|∑ k : Fin d, M i k * B_fin k l ω| ^ (2 : ℝ)) =
            |∑ k : Fin d, M i k * B_fin k l ω| ^ (2 : ℝ)
          rfl)).sub (memLp_const _)
      refine ⟨hF_eq ▸ integrable_abs_rpow_of_memLp h2α0 hX_Lp, ?_⟩
      rw [hF_eq]
      refine hbound.trans_eq ?_
      have hm0 : ∫ ω, |A r_last (⟨0, hd1⟩ : Fin d).1 (⟨0, hm_last1⟩ : Fin m_last).1 ω| ^
            (2 * α * 2) ∂μ = M4_last := by
        rw [show 2 * α * 2 = 4 * α by ring,
          identDistrib_integral_abs_rpow (hiid r_last 0 0) (4 * α)]
      rw [hm0]
      simp only [show α * 2 - 1 = 2 * α - 1 by ring, show 2 * α * 2 = 4 * α by ring]
      rfl
    obtain ⟨_, hT₁_le⟩ := indepFun_integral_le_of_cond hind_split hP'_ae hB_ae hF_meas
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hG_int
      (fun M ↦ (hcond M).1) (fun M ↦ (hcond M).2)
    have hT₁_eq : (fun ω ↦ |T₁ ω| ^ (2 * α)) = fun ω ↦ F (P' ω) (B_mat ω) := by
      ext ω
      dsimp only [T₁, F, condMean, P, P', B_mat]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc (m_last : ℝ) v_last, randomMatrixProd_succ]
      rfl
    have hT₁_int' : Integrable (fun ω ↦ |T₁ ω| ^ (2 * α)) μ := by
      rw [hT₁_eq]
      exact (indepFun_integral_le_of_cond hind_split hP'_ae hB_ae hF_meas
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hG_int
        (fun M ↦ (hcond M).1) (fun M ↦ (hcond M).2)).1
    have hT₁_bound : ∫ ω, |T₁ ω| ^ (2 * α) ∂μ ≤
        K₂ * C_ent * (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
          (m_last : ℝ) ^ (-α) * ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ := by
      have hG_eval : ∫ ω, G (P' ω) ∂μ =
          K₂ * (d : ℝ) ^ (2 * α - 1) * (m_last : ℝ) ^ α *
            (∑ k : Fin d, ∫ ω, |P' ω i k| ^ (4 * α) ∂μ) * M4_last := by
        dsimp only [G]
        rw [integral_mul_const, integral_const_mul, integral_finsetSum Finset.univ
          fun k _ ↦ hP'_4α_int k]
      set B_ent : ℝ := C_ent * (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (2 * α) *
        ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (4 * α) ∂μ
      have hsum_ent : ∑ k : Fin d, ∫ ω, |P' ω i k| ^ (4 * α) ∂μ ≤ (d : ℝ) * B_ent := by
        calc ∑ k : Fin d, ∫ ω, |P' ω i k| ^ (4 * α) ∂μ
            ≤ (Finset.univ : Finset (Fin d)).card • B_ent :=
              Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ ↦ (hP'_ent k).2
          _ = (d : ℝ) * B_ent := by simp
      have hd_pow : (d : ℝ) ^ (2 * α - 1) * (d : ℝ) = (d : ℝ) ^ (2 * α) := by
        rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
      have hm_pow : (m_last : ℝ) ^ α = (m_last : ℝ) ^ (2 * α) * (m_last : ℝ) ^ (-α) := by
        rw [← Real.rpow_add hm_last_pos]; congr 1; ring
      have hprod_2α : (∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (2 * α) *
            (d : ℝ) ^ (2 * α) * (m_last : ℝ) ^ (2 * α) =
          (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) := by
        rw [← Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hd_pos.le,
          ← Real.mul_rpow (by positivity) hm_last_pos.le, hprod_dims_pred]
        exact congrArg (· ^ (2 * α)) hprod_dims_all
      calc ∫ ω, |T₁ ω| ^ (2 * α) ∂μ
          ≤ ∫ ω, G (P' ω) ∂μ := by rwa [hT₁_eq]
        _ = K₂ * (d : ℝ) ^ (2 * α - 1) * (m_last : ℝ) ^ α *
              (∑ k : Fin d, ∫ ω, |P' ω i k| ^ (4 * α) ∂μ) * M4_last := hG_eval
        _ ≤ K₂ * (d : ℝ) ^ (2 * α - 1) * (m_last : ℝ) ^ α * ((d : ℝ) * B_ent) * M4_last :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_ent (by positivity)) hM4_last_nn
        _ = (K₂ * C_ent) *
              ((∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (2 * α) *
                ((d : ℝ) ^ (2 * α - 1) * (d : ℝ)) * (m_last : ℝ) ^ α) *
              ((∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (4 * α) ∂μ) * M4_last) := by
            dsimp only [B_ent]; ring
        _ = K₂ * C_ent *
              (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
              (m_last : ℝ) ^ (-α) * ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ := by
            rw [hd_pow, hm_pow, ← mul_assoc _ ((m_last : ℝ) ^ (2 * α)), hprod_2α, hprod_M4_all]
            ring
    have hT₂_int : Integrable (fun ω ↦ |T₂ ω| ^ (2 * α)) μ := by
      have hsum_Lp : MemLp (fun ω ↦ ∑ k : Fin d, (P' ω i k) ^ 2) (ENNReal.ofReal (2 * α)) μ :=
        memLp_finsetSum Finset.univ fun k _ ↦
          ((memLp_rpow_of_memLp_abs two_pos h4α0 (hP'_ent k).1).ae_eq
            (ae_of_all _ fun ω ↦ by
              change |P' ω i k| ^ (2 : ℝ) = (P' ω i k) ^ 2
              rw [Real.rpow_two, sq_abs])).mono_exponent
            (ENNReal.ofReal_le_ofReal (by linarith [show (4 * α) / 2 = 2 * α by ring]))
      exact integrable_abs_rpow_of_memLp h2α0
        ((hsum_Lp.const_mul ((m_last : ℝ) * v_last)).sub (memLp_const globalMean))
    have hT₂_bound : ∫ ω, |T₂ ω| ^ (2 * α) ∂μ ≤
        C' * (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
          (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) *
          ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ := by
      have hih_row := hC' A' dims' (fun s ↦ hdims _) hindep' (fun r a b ↦ hiid _ a b)
        (fun r ↦ hmean _) (fun r ↦ hmom _) i
      have hv_pow : v_last ^ (2 * α) ≤ M4_last := by
        have h := integral_sq_rpow_le_four (by linarith : (1 : ℝ) ≤ 2 * α)
          (by rw [show 2 * (2 * α) = 4 * α by ring]; exact hmom r_last)
        rwa [show 2 * (2 * α) = 4 * α by ring] at h
      have hT₂_eq : (fun ω ↦ |T₂ ω| ^ (2 * α)) =
          fun ω ↦ ((m_last : ℝ) * v_last) ^ (2 * α) *
            |∑ k : Fin d, ((P' ω i k) ^ 2 - ∫ ω', (P' ω' i k) ^ 2 ∂μ)| ^ (2 * α) := by
        ext ω
        have hsub_eq : T₂ ω = (m_last : ℝ) * v_last *
            ∑ k : Fin d, ((P' ω i k) ^ 2 - ∫ ω', (P' ω' i k) ^ 2 ∂μ) := by
          dsimp only [T₂, condMean, globalMean]; rw [Finset.sum_sub_distrib, mul_sub]
        rw [hsub_eq, abs_mul, abs_of_nonneg (mul_nonneg hm_last_pos.le hv_last_nn),
          Real.mul_rpow (mul_nonneg hm_last_pos.le hv_last_nn) (abs_nonneg _)]
      rw [hT₂_eq, integral_const_mul, Real.mul_rpow hm_last_pos.le hv_last_nn]
      have hprod_dims : (m_last : ℝ) ^ (2 * α) *
            (∏ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) =
          (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) := by
        rw [mul_comm, ← Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          hm_last_pos.le, hprod_dims_all]
      calc (m_last : ℝ) ^ (2 * α) * v_last ^ (2 * α) *
              ∫ ω, |∑ k : Fin d, ((P' ω i k) ^ 2 - ∫ ω', (P' ω' i k) ^ 2 ∂μ)| ^ (2 * α) ∂μ
          ≤ (m_last : ℝ) ^ (2 * α) * M4_last *
              (C' * (∏ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
                (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) *
                ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (4 * α) ∂μ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv_pow (Real.rpow_nonneg hm_last_pos.le _))
              hih_row (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg hm_last_pos.le _) hM4_last_nn)
        _ = C' * ((m_last : ℝ) ^ (2 * α) *
              (∏ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α)) *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) *
              ((∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (4 * α) ∂μ) * M4_last) := by ring
        _ = C' * (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) *
              ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ := by
            rw [hprod_dims, hprod_M4_all]
    have hLHS_int : Integrable (fun ω ↦ |T₁ ω + T₂ ω| ^ (2 * α)) μ := by
      have haesm : AEStronglyMeasurable (fun ω ↦ |T₁ ω + T₂ ω| ^ (2 * α)) μ := by
        have hsum_ae : AEMeasurable (fun ω ↦ T₁ ω + T₂ ω) μ := by
          have heq' : (fun ω ↦ T₁ ω + T₂ ω) =
              fun ω ↦ ∑ l : Fin m_last, ((P ω i l) ^ 2 - ∫ ω', (P ω' i l) ^ 2 ∂μ) :=
            funext fun ω ↦ (hsplit_eq ω).symm
          rw [heq']
          exact Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦
            ((aemeasurable_randomMatrixProd_apply dims hA_ae i l).pow_const 2).sub
              aemeasurable_const
        exact ((measurable_abs_rpow (2 * α)).comp_aemeasurable hsum_ae).aestronglyMeasurable
      refine ((hT₁_int'.add hT₂_int).const_mul (2 ^ (2 * α - 1))).mono' haesm
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact abs_add_rpow_le_two_rpow_mul (by linarith) (T₁ ω) (T₂ ω))
    have hsum_split : (∑ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) =
        (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) +
          (m_last : ℝ) ^ (-α) := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hM : ∫ ω, |T₁ ω + T₂ ω| ^ (2 * α) ∂μ ≤
        2 ^ (2 * α - 1) * (∫ ω, |T₁ ω| ^ (2 * α) ∂μ + ∫ ω, |T₂ ω| ^ (2 * α) ∂μ) := by
      have h1 := integral_mono hLHS_int ((hT₁_int'.add hT₂_int).const_mul (2 ^ (2 * α - 1)))
        fun ω ↦ abs_add_rpow_le_two_rpow_mul (by linarith) (T₁ ω) (T₂ ω)
      rw [integral_const_mul] at h1
      change ∫ ω, |T₁ ω + T₂ ω| ^ (2 * α) ∂μ ≤
          2 ^ (2 * α - 1) * ∫ a, (|T₁ a| ^ (2 * α) + |T₂ a| ^ (2 * α)) ∂μ at h1
      rwa [integral_add hT₁_int' hT₂_int] at h1
    have hLHS_eq :
        (fun ω ↦ |∑ l : Fin m_last, ((P ω i l) ^ 2 - ∫ ω', (P ω' i l) ^ 2 ∂μ)| ^ (2 * α)) =
        fun ω ↦ |T₁ ω + T₂ ω| ^ (2 * α) := funext fun ω ↦ by rw [hsplit_eq ω]
    rw [hLHS_eq]
    refine hM.trans ?_
    have hD_nn : 0 ≤ (∏ r : Fin (p' + 1),
          (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
        ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ :=
      mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)
        (Finset.prod_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hm_neg_nn : 0 ≤ (m_last : ℝ) ^ (-α) := Real.rpow_nonneg hm_last_pos.le _
    have hih_sum_nn : 0 ≤ ∑ r : Fin p',
        (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hM1 : K₂ * C_ent ≤ max (K₂ * C_ent) C' := le_max_left _ _
    have hM2 : C' ≤ max (K₂ * C_ent) C' := le_max_right _ _
    calc 2 ^ (2 * α - 1) * (∫ ω, |T₁ ω| ^ (2 * α) ∂μ + ∫ ω, |T₂ ω| ^ (2 * α) ∂μ)
        ≤ 2 ^ (2 * α - 1) *
            (K₂ * C_ent *
              (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
              (m_last : ℝ) ^ (-α) * ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ +
            C' * (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) *
              ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ) :=
          mul_le_mul_of_nonneg_left (add_le_add hT₁_bound hT₂_bound) (by positivity)
      _ ≤ 2 ^ (2 * α - 1) *
            (max (K₂ * C_ent) C' *
              (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
              (m_last : ℝ) ^ (-α) * ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ +
            max (K₂ * C_ent) C' *
              (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
              (∑ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) *
              ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · nlinarith [mul_nonneg hD_nn hm_neg_nn]
          · nlinarith [mul_nonneg hD_nn hih_sum_nn]
      _ = C * (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 * α) *
            (∑ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-α)) *
            ∏ r : Fin (p' + 1), ∫ ω, |A r 0 0 ω| ^ (4 * α) ∂μ := by
          rw [hsum_split]; dsimp only [C]; ring

end RowVarianceConcentration

end Papers.arxiv_2502_06711
