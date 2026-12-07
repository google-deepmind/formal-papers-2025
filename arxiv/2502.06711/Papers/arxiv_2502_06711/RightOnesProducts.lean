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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_06711.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2502_06711.ProductColRowConcentration
import Papers.arxiv_2502_06711.ProductSplitting
import Papers.arxiv_2502_06711.RightOnesModerateDeviation
import Papers.arxiv_2502_06711.RightOnesTruncation
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Products of Random Matrices Ending with All-Ones and Iterated Decomposition

This module proves the asymptotic law of large numbers in probability (`\label{t.P1}`,
`\label{e.P1}`) for the $\ell^\infty \to \ell^\infty$ operator norm of products of independent
random matrices with i.i.d. centered unit-variance $L^4$ entries followed on the right by an
all-ones matrix $\mathbf{1}_{n_p, m}$, constructs a joint standard Gaussian witness, and formalizes
the iterated operator-norm factorization (`\label{l.decomp}`) for alternating products of
compatible matrices separated by internal all-ones matrices.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm_fun`,
  `tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm`: balanced convergence in probability of
  $m^{-1} (2 n_1 \cdots n_p \log n_0)^{-1/2} \|P \mathbf{1}_{n_p, m}\|$ to `1` for `p ≥ 1`.
* `exists_gaussian_rightOnes_randomMatrixProd_witness`: intended-domain standard Gaussian
  random-matrix product witness jointly satisfying all hypotheses of
  `tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm`.
* `altOnesProd`, `altOnesProd_def`, `altOnesProd_zero`, `altOnesProd_succ`: alternating product
  $B_0 \mathbf{1}_{c_0, r_1} B_1 \cdots \mathbf{1}_{c_{k-1}, r_k} B_k$ of compatible matrices.
* `linfty_opNorm_altOnesProd`: inductive factorization breaking `‖altOnesProd B‖` into
  `B₀ * ones`, internal `ones * Bᵣ * ones`, and `ones * Bₖ`.

## Source correspondence

In Jean-Christophe Mourrat, *Operator $\ell^\infty \to \ell^\infty$ norm of products of random
matrices with iid entries* (`arXiv:2502.06711`), `matrix_norms.tex`:

* `\label{t.P1}`, `\label{e.P1}` (lines 314--328, 1666--1691):
  `tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm_fun`,
  `tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm`.
* Iterated `\label{l.decomp}` reduction (lines 360--361):
  `altOnesProd` and `linfty_opNorm_altOnesProd`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2502_06711

/-! ### 1. Analytic and Moment Helpers -/

section Helpers

private lemma abs_sqrt_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |√x - 1| ≤ |x - 1| := by
  have hge1 : 1 ≤ √x + 1 := by linarith [Real.sqrt_nonneg x]
  have hprod : (√x - 1) * (√x + 1) = x - 1 := by nlinarith [Real.sq_sqrt hx]
  calc |√x - 1| = |√x - 1| * 1 := (mul_one _).symm
    _ ≤ |√x - 1| * |√x + 1| :=
        mul_le_mul_of_nonneg_left (hge1.trans (le_abs_self _)) (abs_nonneg _)
    _ = |(√x - 1) * (√x + 1)| := (abs_mul _ _).symm
    _ = |x - 1| := by rw [hprod]

private lemma tendsto_inv_log_sq_atTop :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-2 : ℝ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_log_div_rpow_one_tenth_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 10 by norm_num)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

private lemma memLp_rowSum_randomMatrixProd
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : (1 : ℝ) / 2 ≤ α)
    (A : Fin p → ℕ → ℕ → Ω → ℝ) (dims : Fin (p + 1) → ℕ)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ)
    (i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩)) :
    MemLp (fun ω ↦ ∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩),
      randomMatrixProd A dims ω i j) (ENNReal.ofReal (2 * α)) μ := by
  obtain ⟨_, _, hmom_entry⟩ := exists_const_moment_randomMatrixProd_entry hp hα
  exact memLp_finsetSum Finset.univ fun j _ ↦
    (hmom_entry A dims hindep hiid hmean hmom i j).1

private lemma aemeasurable_randomMatrixProd_entry_of_iid
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {A : Fin p → ℕ → ℕ → Ω → ℝ}
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) :
    ∀ r i j, AEMeasurable (A r i j) μ :=
  fun r i j ↦ (hiid r i j).aemeasurable_fst

end Helpers

/-! ### 2. Products Ending with All-Ones (`\label{t.P1}`) -/

section RightOnesProducts

private theorem tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm_aux
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (k : ℕ) :
    ∀ {A : Fin (k + 1) → ℕ → ℕ → Ω → ℝ}
      {m : (Fin (k + 2) → ℕ) → ℕ}, (∀ dims, 1 ≤ m dims) →
      iIndepFun (fun q : Fin (k + 1) × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ →
      (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) →
      (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) →
      (∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1) →
      (∀ r, MemLp (A r 0 0) 4 μ) →
      TendstoInProbBalanced μ
        (fun (dims : Fin (k + 2) → ℕ) ω ↦
          (m dims : ℝ)⁻¹ *
            (2 * (∏ r : Fin (k + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
              Real.log (dims ⟨0, Nat.zero_lt_succ (k + 1)⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
            ‖randomMatrixProd A dims ω *
              ones (dims ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) (m dims)‖)
        (fun _ ↦ 1) := by
  induction k with
  | zero =>
    intro A m hm hindep hiid hmean hvar hmom
    have hind0 : iIndepFun (Function.uncurry (A 0)) μ := by
      change iIndepFun (fun u : ℕ × ℕ ↦ A 0 u.1 u.2) μ
      exact hindep.precomp (g := fun u : ℕ × ℕ ↦ ((0 : Fin 1), u.1, u.2)) fun u₁ u₂ h ↦ by
        rcases u₁ with ⟨i₁, j₁⟩; rcases u₂ with ⟨i₂, j₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 h.2.2
    have ha_sq : ∀ n : ℕ, ∑ _j : Fin n, ((1 : ℝ) ^ 2) = (n : ℝ) := fun n ↦ by simp
    have ha_bdd : ∀ (n : ℕ) (j : Fin n), |(1 : ℝ)| ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := fun n j ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.pos j).ne'
      simpa using Real.one_le_rpow hn1 (by positivity)
    have ha_fourth : Tendsto
        (fun n : ℕ ↦ (∑ _j : Fin n, ((1 : ℝ) ^ 4)) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)))
        atTop (𝓝 0) := by
      have hcongr : ∀ᶠ n : ℕ in atTop,
          (∑ _j : Fin n, ((1 : ℝ) ^ 4)) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) =
            (Real.log (n : ℝ)) ^ (-2 : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog_pos : 0 < Real.log (n : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog_pos.le,
          Real.rpow_natCast]
        field_simp [hn_pos.ne', hlog_pos.ne']
      exact tendsto_inv_log_sq_atTop.congr' (hcongr.mono fun _ h ↦ h.symm)
    have hmd := tendstoInProbBalanced_max_abs_weighted_rowSum hind0 (hiid 0) (hmean 0) (hvar 0)
      (hmom 0) (fun _ _ ↦ 1) ha_sq ha_bdd ha_fourth
    refine hmd.congr_of_le (N₀ := 1) fun dims hdims ↦ ?_
    ext ω
    have hn0 : 1 ≤ dims 0 := hdims 0
    have hinv : (m dims : ℝ)⁻¹ *
        ‖randomMatrixProd A dims ω * ones (dims ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩) (m dims)‖ =
        rowSupNorm (fun i : Fin (dims 0) ↦
          ∑ j : Fin (dims 1), (1 : ℝ) * A 0 i.1 j.1 ω) := by
      rw [inv_mul_linfty_opNorm_mul_ones_eq_sup' hn0 (hm dims), rowSupNorm_eq_sup' hn0]
      refine Finset.sup'_congr _ rfl fun i _ ↦ congrArg abs ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [randomMatrixProd_one]
    have hprod_dim : (∏ r : Fin (0 + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) =
        (dims 1 : ℝ) := by
      rw [Fin.prod_univ_one]; rfl
    have hdim0 : (dims ⟨0, Nat.zero_lt_succ 1⟩ : ℝ) = (dims 0 : ℝ) := rfl
    rw [← hinv, hprod_dim, hdim0]
    ring
  | succ q ih =>
    intro A m hm hindep hiid hmean hvar hmom
    let p' : ℕ := q + 1
    have hp' : 1 ≤ p' := Nat.succ_pos q
    let B : ℕ → ℕ → Ω → ℝ := A ⟨0, Nat.zero_lt_succ p'⟩
    let A' : Fin p' → ℕ → ℕ → Ω → ℝ := tailArray A
    have hind_B : iIndepFun (Function.uncurry B) μ := by
      change iIndepFun (fun u : ℕ × ℕ ↦ A ⟨0, Nat.zero_lt_succ p'⟩ u.1 u.2) μ
      exact hindep.precomp (g := fun u : ℕ × ℕ ↦ (⟨0, Nat.zero_lt_succ p'⟩, u.1, u.2))
        fun u₁ u₂ h ↦ by
          rcases u₁ with ⟨i₁, j₁⟩; rcases u₂ with ⟨i₂, j₂⟩
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2.1 h.2.2
    have hiid_B : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ := hiid ⟨0, Nat.zero_lt_succ p'⟩
    have hmean_B : ∫ ω, B 0 0 ω ∂μ = 0 := hmean ⟨0, Nat.zero_lt_succ p'⟩
    have hvar_B : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1 := hvar ⟨0, Nat.zero_lt_succ p'⟩
    have hmom_B : MemLp (B 0 0) 4 μ := hmom ⟨0, Nat.zero_lt_succ p'⟩
    have hind_A' : iIndepFun (fun u : Fin p' × ℕ × ℕ ↦ A' u.1 u.2.1 u.2.2) μ :=
      iIndepFun_tail_of_succ hindep
    have hiid_A' : ∀ r i j, IdentDistrib (A' r i j) (A' r 0 0) μ μ :=
      fun r i j ↦ hiid ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ i j
    have hmean_A' : ∀ r, ∫ ω, A' r 0 0 ω ∂μ = 0 :=
      fun r ↦ hmean ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
    have hvar_A' : ∀ r, ∫ ω, (A' r 0 0 ω) ^ 2 ∂μ = 1 :=
      fun r ↦ hvar ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
    have hmom_A' : ∀ r, MemLp (A' r 0 0) 4 μ :=
      fun r ↦ hmom ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
    have h4_eq : (4 : ℝ≥0∞) = ENNReal.ofReal (2 * (2 : ℝ)) := by norm_num
    have hmom_A'_4 : ∀ r, MemLp (A' r 0 0) (ENNReal.ofReal (2 * (2 : ℝ))) μ :=
      fun r ↦ h4_eq ▸ hmom_A' r
    have hA_ae : ∀ r i j, AEMeasurable (A r i j) μ :=
      aemeasurable_randomMatrixProd_entry_of_iid hiid
    have hA'_ae : ∀ r i j, AEMeasurable (A' r i j) μ :=
      fun r i j ↦ hA_ae ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ i j
    have h_ih := ih (m := fun _ ↦ 1) (fun _ ↦ le_rfl) hind_A' hiid_A' hmean_A' hvar_A' hmom_A'
    obtain ⟨C_sq, hC_sq0, hC_sq⟩ :=
      exists_const_rowSum_sq_concentration_randomMatrixProd hp' (α := 2) (by norm_num) le_rfl
    obtain ⟨C_r4, hC_r40, hC_r4⟩ :=
      exists_const_rowSum_rpow_randomMatrixProd hp' (α := 2) (by norm_num)
    let prodM4' : ℝ := ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * (2 : ℝ)) ∂μ
    have hprodM4'_nn : 0 ≤ prodM4' :=
      Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [tendstoInProbBalanced_iff]
    intro C ε hε δ hδ
    let C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    let ε₁ : ℝ := min (ε / 4) (1 / 2)
    have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
    have hε₁_le : ε₁ ≤ 1 / 2 := min_le_right _ _
    have hε₁_eps : ε₁ ≤ ε / 4 := min_le_left _ _
    let δ₅ : ℝ := δ / 5
    have hδ₅_pos : 0 < δ₅ := by positivity
    obtain ⟨η, hη_pos, N_md, hN_md3, h_md⟩ :=
      exists_eta_max_abs_random_weighted_rowSum_prob_le hind_B hiid_B hmean_B hvar_B hmom_B
        hC'_pos hε₁_pos hδ₅_pos
    obtain ⟨N_ih, hN_ih⟩ := (tendstoInProbBalanced_iff _ _ _).mp h_ih C' 1 one_pos δ₅ hδ₅_pos
    obtain ⟨N_V, hN_V_gt⟩ :=
      exists_nat_gt ((C_sq * prodM4' * (p' : ℝ) / ε₁ ^ 2) / δ₅)
    have ht_4 : Tendsto
        (fun n : ℕ ↦ (4 * C_r4 * prodM4' / η) * (Real.log (n : ℝ)) ^ (-2 : ℝ))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_log_sq_atTop.const_mul (4 * C_r4 * prodM4' / η)
    obtain ⟨N_4, hN_4⟩ := eventually_atTop.mp ((tendsto_order.mp ht_4).2 δ₅ hδ₅_pos)
    obtain ⟨N_log, hN_log⟩ :=
      eventually_atTop.mp ((tendsto_order.mp tendsto_log_div_rpow_one_tenth_atTop).2
        (1 / 16 : ℝ) (by norm_num))
    let N : ℕ := max N_md (max N_ih (max (max N_V 1) (max N_4 N_log)))
    refine ⟨N, fun dims hdims hbal ↦ ?_⟩
    have hdims_Nmd : ∀ q, N_md ≤ dims q := fun q ↦ (le_max_left _ _).trans (hdims q)
    have hdims_Nih : ∀ q, N_ih ≤ dims q := fun q ↦
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hdims q)
    have hdims_NV : ∀ q, N_V ≤ dims q := fun q ↦
      (((le_max_left N_V 1).trans (le_max_left _ _)).trans
        ((le_max_right N_ih _).trans (le_max_right N_md _))).trans (hdims q)
    have hdims_NV1 : 1 ≤ N_V ∨ True := Or.inr trivial
    have hdims_N4 : ∀ q, N_4 ≤ dims q := fun q ↦
      (((le_max_left N_4 N_log).trans (le_max_right _ _)).trans
        ((le_max_right N_ih _).trans (le_max_right N_md _))).trans (hdims q)
    have hdims_Nlog : ∀ q, N_log ≤ dims q := fun q ↦
      (((le_max_right N_4 N_log).trans (le_max_right _ _)).trans
        ((le_max_right N_ih _).trans (le_max_right N_md _))).trans (hdims q)
    let n₀ : ℕ := dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩
    let n₁ : ℕ := dims ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ p')⟩
    let n_last : ℕ := dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
    have hn₀_Nmd : N_md ≤ n₀ := hdims_Nmd _
    have hn₁_Nmd : N_md ≤ n₁ := hdims_Nmd _
    have hn₀3 : 3 ≤ n₀ := hN_md3.trans hn₀_Nmd
    have hn₁3 : 3 ≤ n₁ := hN_md3.trans hn₁_Nmd
    have hdims1 : ∀ q, 1 ≤ dims q := fun q ↦ (by omega : 1 ≤ 3).trans (hN_md3.trans (hdims_Nmd q))
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (hdims1 _)
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (hdims1 _)
    have hlogn₀_pos : 0 < Real.log (n₀ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n₀))
    have hlogn₁_pos : 0 < Real.log (n₁ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n₁))
    have hbal' : ∀ q q', (dims q : ℝ) ≤ C' * (dims q' : ℝ) := fun q q' ↦
      (hbal q q').trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _))
    have hn₀Cn₁ : (n₀ : ℝ) ≤ C' * (n₁ : ℝ) := hbal' _ _
    have hn₁Cn₀ : (n₁ : ℝ) ≤ C' * (n₀ : ℝ) := hbal' _ _
    let dims' : Fin (p' + 1) → ℕ := tailDims dims
    let P' : Ω → Matrix (Fin n₁) (Fin n_last) ℝ := randomMatrixProd A' dims'
    let S_row : Ω → Fin n₁ → ℝ := fun ω j ↦ ∑ k : Fin n_last, P' ω j k
    let V : Ω → ℝ := fun ω ↦ ∑ j : Fin n₁, (S_row ω j) ^ 2
    let d_rest : ℝ := ∏ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)
    let d_prod_tail : ℝ := ∏ s : Fin (p' + 1), (dims' s : ℝ)
    have hd_rest_pos : 0 < d_rest :=
      Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (hdims1 _)
    have hd_tail_eq : d_prod_tail = (n₁ : ℝ) * d_rest := by
      dsimp only [d_prod_tail, d_rest, dims']
      rw [Fin.prod_univ_succ]
      rfl
    have hd_tail_pos : 0 < d_prod_tail := hd_tail_eq ▸ mul_pos hn₁_pos hd_rest_pos
    have hd_all_eq : (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) =
        d_prod_tail := rfl
    let W : Ω → ℝ := fun ω ↦ V ω / d_prod_tail
    let a : Fin n₁ → Ω → ℝ := fun j ω ↦
      if 0 < V ω then S_row ω j / √(V ω / (n₁ : ℝ)) else 1
    let X_a : Ω → ℝ := fun ω ↦
      ((2 : ℝ) * (n₁ : ℝ) * Real.log (n₀ : ℝ)) ^ (-(1 / 2 : ℝ)) *
        rowSupNorm (fun i : Fin n₀ ↦ ∑ j : Fin n₁, a j ω * B i.1 j.1 ω)
    let U_all : Ω → ℝ := fun ω ↦
      (m dims : ℝ)⁻¹ *
        (2 * (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
          Real.log (n₀ : ℝ)) ^ (-(1 / 2 : ℝ)) *
        ‖randomMatrixProd A dims ω * ones n_last (m dims)‖
    -- 1. Relate U_all to √W * X_a when 0 < V ω
    have hU_eq_on : ∀ ω, 0 < V ω → U_all ω = √(W ω) * X_a ω := fun ω hV ↦ by
      have hnorm_row : (m dims : ℝ)⁻¹ * ‖randomMatrixProd A dims ω * ones n_last (m dims)‖ =
          rowSupNorm (fun i : Fin n₀ ↦ ∑ j : Fin n₁, S_row ω j * B i.1 j.1 ω) := by
        rw [inv_mul_linfty_opNorm_mul_ones_eq_sup' (hdims1 _) (hm dims),
          rowSupNorm_eq_sup' (hdims1 _)]
        refine Finset.sup'_congr _ rfl fun i _ ↦ congrArg abs ?_
        have hcons : ∀ k : Fin n_last, randomMatrixProd A dims ω i k =
            ∑ j : Fin n₁, B i.1 j.1 ω * P' ω j k := fun k ↦ by
          rw [randomMatrixProd_cons, Matrix.mul_apply]
          rfl
        simp_rw [hcons]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [S_row]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hV_div_pos : 0 < V ω / (n₁ : ℝ) := div_pos hV hn₁_pos
      have hc_nn : 0 ≤ √(V ω / (n₁ : ℝ)) := Real.sqrt_nonneg _
      have ha_mul : ∀ j : Fin n₁, S_row ω j = √(V ω / (n₁ : ℝ)) * a j ω := fun j ↦ by
        dsimp only [a]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hV h),
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr hV_div_pos).ne']
      have hsup_eq : rowSupNorm (fun i : Fin n₀ ↦ ∑ j : Fin n₁, S_row ω j * B i.1 j.1 ω) =
          √(V ω / (n₁ : ℝ)) *
            rowSupNorm (fun i : Fin n₀ ↦ ∑ j : Fin n₁, a j ω * B i.1 j.1 ω) := by
        have hsum_eq : (fun i : Fin n₀ ↦ ∑ j : Fin n₁, S_row ω j * B i.1 j.1 ω) =
            fun i : Fin n₀ ↦ √(V ω / (n₁ : ℝ)) * ∑ j : Fin n₁, a j ω * B i.1 j.1 ω := by
          ext i
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ha_mul j, mul_assoc]
        rw [hsum_eq, rowSupNorm_mul_nonneg hc_nn]
      have hW_eq : √(W ω) = √(V ω / (n₁ : ℝ)) * d_rest ^ (-(1 / 2 : ℝ)) := by
        dsimp only [W]
        rw [hd_tail_eq, show V ω / ((n₁ : ℝ) * d_rest) = (V ω / (n₁ : ℝ)) / d_rest by ring,
          Real.sqrt_div hV_div_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow d_rest,
          Real.rpow_neg hd_rest_pos.le]
      have hscale_eq :
          (2 * (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
            Real.log (n₀ : ℝ)) ^ (-(1 / 2 : ℝ)) =
          d_rest ^ (-(1 / 2 : ℝ)) *
            ((2 : ℝ) * (n₁ : ℝ) * Real.log (n₀ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        rw [hd_all_eq, hd_tail_eq,
          show 2 * ((n₁ : ℝ) * d_rest) * Real.log (n₀ : ℝ) =
            d_rest * ((2 : ℝ) * (n₁ : ℝ) * Real.log (n₀ : ℝ)) by ring,
          Real.mul_rpow hd_rest_pos.le (by positivity)]
      dsimp only [U_all, X_a]
      calc (m dims : ℝ)⁻¹ *
            (2 * (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
              Real.log (n₀ : ℝ)) ^ (-(1 / 2 : ℝ)) *
            ‖randomMatrixProd A dims ω * ones n_last (m dims)‖
          = (2 * (∏ r : Fin (p' + 1), (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
              Real.log (n₀ : ℝ)) ^ (-(1 / 2 : ℝ)) *
              ((m dims : ℝ)⁻¹ * ‖randomMatrixProd A dims ω * ones n_last (m dims)‖) := by
            ring
        _ = (d_rest ^ (-(1 / 2 : ℝ)) *
              ((2 : ℝ) * (n₁ : ℝ) * Real.log (n₀ : ℝ)) ^ (-(1 / 2 : ℝ))) *
              (√(V ω / (n₁ : ℝ)) *
                rowSupNorm (fun i : Fin n₀ ↦ ∑ j : Fin n₁, a j ω * B i.1 j.1 ω)) := by
            rw [hscale_eq, hnorm_row, hsup_eq]
        _ = (√(V ω / (n₁ : ℝ)) * d_rest ^ (-(1 / 2 : ℝ))) *
              (((2 : ℝ) * (n₁ : ℝ) * Real.log (n₀ : ℝ)) ^ (-(1 / 2 : ℝ)) *
                rowSupNorm (fun i : Fin n₀ ↦ ∑ j : Fin n₁, a j ω * B i.1 j.1 ω)) := by
            ring
        _ = √(W ω) * _ := by rw [hW_eq]
    -- 2. Subset inclusion for {ω | ε ≤ |U_all ω - 1|}
    have hsub_main : {ω | ε ≤ |U_all ω - 1|} ⊆
        {ω | ε₁ ≤ |W ω - 1|} ∪ {ω | ε₁ ≤ |X_a ω - 1|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      obtain ⟨hW_lt, hXa_lt⟩ := hnot
      have hW_gt : 1 / 2 < W ω := by
        have := (abs_lt.mp hW_lt).1
        linarith
      have hV_pos : 0 < V ω := by
        have hW_pos : 0 < W ω := by linarith
        dsimp only [W] at hW_pos
        exact (div_pos_iff_of_pos_right hd_tail_pos).mp hW_pos
      have hsqrt_err : |√(W ω) - 1| < ε₁ :=
        (abs_sqrt_sub_one_le (by linarith)).trans_lt hW_lt
      have hsqrt_bdd : √(W ω) < 2 := by
        have := (abs_lt.mp hsqrt_err).2
        linarith
      have hsqrt_nn : 0 ≤ √(W ω) := Real.sqrt_nonneg _
      have herr : |U_all ω - 1| < ε := by
        rw [hU_eq_on ω hV_pos]
        calc |√(W ω) * X_a ω - 1|
            = |√(W ω) * (X_a ω - 1) + (√(W ω) - 1)| := by ring_nf
          _ ≤ |√(W ω) * (X_a ω - 1)| + |√(W ω) - 1| := abs_add_le _ _
          _ = √(W ω) * |X_a ω - 1| + |√(W ω) - 1| := by
              rw [abs_mul, abs_of_nonneg hsqrt_nn]
          _ ≤ 2 * |X_a ω - 1| + |√(W ω) - 1| :=
              add_le_add (mul_le_mul_of_nonneg_right hsqrt_bdd.le (abs_nonneg _)) le_rfl
          _ < 2 * ε₁ + ε₁ := add_lt_add (mul_lt_mul_of_pos_left hXa_lt two_pos) hsqrt_err
          _ ≤ ε := by linarith
      simp only [Set.mem_ofPred_eq] at hω
      linarith
    -- 3. Bound P[ε₁ ≤ |W - 1|] ≤ δ₅ (hence also P[V < (1/2) * d_prod_tail] ≤ δ₅)
    have hW_prob : μ.real {ω | ε₁ ≤ |W ω - 1|} ≤ δ₅ := by
      have hV_Lp : MemLp (fun ω ↦ V ω - d_prod_tail) (ENNReal.ofReal 2) μ := by
        have hsum_Lp : MemLp V (ENNReal.ofReal 2) μ :=
          memLp_finsetSum Finset.univ fun j _ ↦ by
            have hrow_Lp := memLp_rowSum_randomMatrixProd hp' (by norm_num : (1 : ℝ) / 2 ≤ 2)
              A' dims' hind_A' hiid_A' hmean_A' hmom_A'_4 j
            have hsq := (memLp_rpow_of_memLp_abs two_pos (by norm_num) hrow_Lp).ae_eq
              (ae_of_all _ fun ω ↦ by
                change |S_row ω j| ^ (2 : ℝ) = (S_row ω j) ^ 2
                rw [Real.rpow_two, sq_abs])
            rwa [show (2 * (2 : ℝ)) / 2 = 2 by norm_num] at hsq
        exact hsum_Lp.sub (memLp_const _)
      have hint_V : Integrable (fun ω ↦ |V ω - d_prod_tail| ^ (2 : ℝ)) μ :=
        integrable_abs_rpow_of_memLp two_pos hV_Lp
      have hset : {ω | ε₁ ≤ |W ω - 1|} =
          {ω | (ε₁ * d_prod_tail) ^ (2 : ℝ) ≤ |V ω - d_prod_tail| ^ (2 : ℝ)} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        have hdiv : W ω - 1 = (V ω - d_prod_tail) / d_prod_tail := by
          dsimp only [W]; field_simp [hd_tail_pos.ne']
        rw [hdiv, abs_div, abs_of_pos hd_tail_pos, le_div_iff₀ hd_tail_pos,
          Real.rpow_le_rpow_iff (mul_nonneg hε₁_pos.le hd_tail_pos.le) (abs_nonneg _) two_pos]
      have hmarkov : (ε₁ * d_prod_tail) ^ (2 : ℝ) *
            μ.real {ω | (ε₁ * d_prod_tail) ^ (2 : ℝ) ≤ |V ω - d_prod_tail| ^ (2 : ℝ)} ≤
          ∫ ω, |V ω - d_prod_tail| ^ (2 : ℝ) ∂μ :=
        mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_V _
      have hconc := hC_sq A' dims' (fun s ↦ hdims1 _) hind_A' hiid_A' hmean_A' hvar_A' hmom_A'_4
      have hsum_le : (∑ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ) ^ (1 - (2 : ℝ))) ≤
          (p' : ℝ) / (N_V : ℝ) := by
        have hN_V_pos : (0 : ℝ) < (N_V : ℝ) := by
          have h0 : 0 ≤ C_sq * prodM4' * (p' : ℝ) / ε₁ ^ 2 / δ₅ := by positivity
          linarith
        have hterm : ∀ r : Fin p',
            (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ) ^ (1 - (2 : ℝ)) ≤ (N_V : ℝ)⁻¹ := fun r ↦ by
          have hge : (N_V : ℝ) ≤ (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ) := by
            exact_mod_cast hdims_NV _
          rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
          exact inv_anti₀ hN_V_pos hge
        calc ∑ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ) ^ (1 - (2 : ℝ))
            ≤ (Finset.univ : Finset (Fin p')).card • (N_V : ℝ)⁻¹ :=
              Finset.sum_le_card_nsmul Finset.univ _ _ fun r _ ↦ hterm r
          _ = (p' : ℝ) / (N_V : ℝ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
      have hed_pos : 0 < (ε₁ * d_prod_tail) ^ (2 : ℝ) :=
        Real.rpow_pos_of_pos (mul_pos hε₁_pos hd_tail_pos) _
      have hprob_le : μ.real {ω | ε₁ ≤ |W ω - 1|} ≤
          (C_sq * prodM4' * (p' : ℝ) / ε₁ ^ 2) / (N_V : ℝ) := by
        rw [hset]
        refine ((le_div_iff₀' hed_pos).mpr (hmarkov.trans hconc)).trans ?_
        have hnum_le : C_sq * d_prod_tail ^ (2 : ℝ) *
              (∑ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ) ^ (1 - (2 : ℝ))) *
              prodM4' ≤
            C_sq * d_prod_tail ^ (2 : ℝ) * ((p' : ℝ) / (N_V : ℝ)) * prodM4' :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_le
              (mul_nonneg hC_sq0 (Real.rpow_nonneg hd_tail_pos.le _)))
            hprodM4'_nn
        refine (div_le_div_of_nonneg_right hnum_le hed_pos.le).trans_eq ?_
        rw [Real.mul_rpow hε₁_pos.le hd_tail_pos.le, Real.rpow_two, Real.rpow_two]
        have hd2_ne : d_prod_tail ^ 2 ≠ 0 := pow_ne_zero 2 hd_tail_pos.ne'
        field_simp [hε₁_pos.ne', hd2_ne]
      have hNV_le : (C_sq * prodM4' * (p' : ℝ) / ε₁ ^ 2) / (N_V : ℝ) ≤ δ₅ := by
        have hN_V_pos : (0 : ℝ) < (N_V : ℝ) := by
          have h0 : 0 ≤ C_sq * prodM4' * (p' : ℝ) / ε₁ ^ 2 / δ₅ := by positivity
          linarith
        rw [div_le_iff₀ hN_V_pos]
        exact ((div_lt_iff₀ hδ₅_pos).mp hN_V_gt).le.trans_eq (mul_comm _ _)
      exact hprob_le.trans hNV_le
    have hV_low_prob : μ.real {ω | V ω < (1 / 2 : ℝ) * d_prod_tail} ≤ δ₅ := by
      have hsubV : {ω | V ω < (1 / 2 : ℝ) * d_prod_tail} ⊆ {ω | ε₁ ≤ |W ω - 1|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hW_lt : W ω < 1 / 2 := by
          dsimp only [W]; exact (div_lt_iff₀ hd_tail_pos).mpr (by linarith)
        linarith [le_abs_self (1 - W ω), abs_sub_comm (W ω) 1]
      exact (measureReal_mono hsubV).trans hW_prob
    -- 4. Measurability and independence of `a` with respect to `B`
    let g_a : Matrix (Fin n₁) (Fin n_last) ℝ → (Fin n₁ → ℝ) := fun M j ↦
      if 0 < ∑ l : Fin n₁, (∑ k : Fin n_last, M l k) ^ 2 then
        (∑ k : Fin n_last, M j k) /
          √((∑ l : Fin n₁, (∑ k : Fin n_last, M l k) ^ 2) / (n₁ : ℝ))
      else 1
    have hg_a_meas : Measurable g_a := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      have hV_m : Measurable (fun M : Matrix (Fin n₁) (Fin n_last) ℝ ↦
          ∑ l : Fin n₁, (∑ k : Fin n_last, M l k) ^ 2) :=
        Finset.measurable_sum Finset.univ fun l _ ↦
          (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_id.eval_matrix (i := l) (j := k)).pow_const 2
      have hS_m : Measurable (fun M : Matrix (Fin n₁) (Fin n_last) ℝ ↦
          ∑ k : Fin n_last, M j k) :=
        Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_id.eval_matrix (i := j) (j := k)
      exact Measurable.ite (measurableSet_lt measurable_const hV_m)
        (hS_m.div ((hV_m.div_const _).sqrt)) measurable_const
    have hP'_ae : AEMeasurable P' μ :=
      aemeasurable_randomMatrixProd dims' hA'_ae
    have ha_eq_comp : (fun ω (j : Fin n₁) ↦ a j ω) = fun ω ↦ g_a (P' ω) := rfl
    have ha_ae : ∀ j : Fin n₁, AEMeasurable (a j) μ := fun j ↦
      (measurable_pi_apply j).comp_aemeasurable (hg_a_meas.comp_aemeasurable hP'_ae)
    have hind_a : IndepFun (fun ω (ij : Fin n₀ × Fin n₁) ↦ B ij.1.1 ij.2.1 ω)
        (fun ω (j : Fin n₁) ↦ a j ω) μ := by
      let Φ : Matrix (Fin n₀) (Fin n₁) ℝ → (Fin n₀ × Fin n₁ → ℝ) := fun M ij ↦ M ij.1 ij.2
      have hΦ_meas : Measurable Φ :=
        measurable_pi_iff.mpr fun ij ↦ measurable_id.eval_matrix (i := ij.1) (j := ij.2)
      exact (indepFun_first_randomMatrixProd_tail dims hindep hA_ae).comp hΦ_meas hg_a_meas
    have hrand_md := h_md hn₀_Nmd hn₁_Nmd hn₀Cn₁ hn₁Cn₀ a ha_ae hind_a
    -- 5. Bound the bad event for `a`
    have ha_sq : ∀ ω, ∑ j : Fin n₁, (a j ω) ^ 2 = (n₁ : ℝ) := fun ω ↦ by
      by_cases hV : 0 < V ω
      · have hV_div_pos : 0 < V ω / (n₁ : ℝ) := div_pos hV hn₁_pos
        have hsq : ∀ j : Fin n₁, (a j ω) ^ 2 = (S_row ω j) ^ 2 / (V ω / (n₁ : ℝ)) := fun j ↦ by
          dsimp only [a]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hV h), div_pow, Real.sq_sqrt hV_div_pos.le]
        simp_rw [hsq, ← Finset.sum_div]
        change V ω / (V ω / (n₁ : ℝ)) = (n₁ : ℝ)
        field_simp [hV.ne', hn₁_pos.ne']
      · simp [a, hV]
    have hlog_n₁_bound : 16 * Real.log (n₁ : ℝ) ≤ (n₁ : ℝ) ^ ((1 : ℝ) / 10) := by
      have h1 : Real.log (n₁ : ℝ) / (n₁ : ℝ) ^ ((1 : ℝ) / 10) ≤ 1 / 16 :=
        (hN_log n₁ (hdims_Nlog _)).le
      have hp10 : 0 < (n₁ : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hn₁_pos _
      rw [div_le_iff₀ hp10] at h1
      linarith
    have hbad_ih : μ.real {ω | 2 * √(2 * d_rest * Real.log (n₁ : ℝ)) < rowSupNorm (S_row ω)} ≤
        δ₅ := by
      have hbal_tail : ∀ q q', (dims' q : ℝ) ≤ C' * (dims' q' : ℝ) :=
        fun q q' ↦ hbal' _ _
      have hih_d := hN_ih dims' (fun q ↦ hdims_Nih _) hbal_tail
      refine (measureReal_mono fun ω hω ↦ ?_).trans hih_d
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hnorm_tail : ((1 : ℕ) : ℝ)⁻¹ * ‖P' ω * ones n_last 1‖ = rowSupNorm (S_row ω) := by
        rw [inv_mul_linfty_opNorm_mul_ones_eq_sup' (hdims1 _) le_rfl,
          rowSupNorm_eq_sup' (hdims1 _)]
      have hden_pos : 0 < 2 * d_rest * Real.log (n₁ : ℝ) := by positivity
      have hinv_eq : (2 * d_rest * Real.log (n₁ : ℝ)) ^ (-(1 / 2 : ℝ)) =
          (√(2 * d_rest * Real.log (n₁ : ℝ)))⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hden_pos.le]
      have hterm_eq : ((1 : ℕ) : ℝ)⁻¹ * (2 * d_rest * Real.log (n₁ : ℝ)) ^ (-(1 / 2 : ℝ)) *
            ‖P' ω * ones n_last 1‖ =
          rowSupNorm (S_row ω) / √(2 * d_rest * Real.log (n₁ : ℝ)) := by
        calc ((1 : ℕ) : ℝ)⁻¹ * (2 * d_rest * Real.log (n₁ : ℝ)) ^ (-(1 / 2 : ℝ)) *
              ‖P' ω * ones n_last 1‖
            = (2 * d_rest * Real.log (n₁ : ℝ)) ^ (-(1 / 2 : ℝ)) *
                (((1 : ℕ) : ℝ)⁻¹ * ‖P' ω * ones n_last 1‖) := by ring
          _ = (√(2 * d_rest * Real.log (n₁ : ℝ)))⁻¹ * rowSupNorm (S_row ω) := by
              rw [hinv_eq, hnorm_tail]
          _ = rowSupNorm (S_row ω) / √(2 * d_rest * Real.log (n₁ : ℝ)) := by ring
      have hsqrt_pos : 0 < √(2 * d_rest * Real.log (n₁ : ℝ)) := Real.sqrt_pos.mpr hden_pos
      have hgt2 : 2 < rowSupNorm (S_row ω) / √(2 * d_rest * Real.log (n₁ : ℝ)) :=
        (lt_div_iff₀ hsqrt_pos).mpr hω
      have heq_goal : ((1 : ℕ) : ℝ)⁻¹ *
          (2 * (∏ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
            Real.log (dims' ⟨0, Nat.zero_lt_succ p'⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖randomMatrixProd A' dims' ω * ones (dims' ⟨p', Nat.lt_succ_self p'⟩) 1‖ =
          rowSupNorm (S_row ω) / √(2 * d_rest * Real.log (n₁ : ℝ)) := hterm_eq
      dsimp only [p'] at heq_goal
      rw [heq_goal]
      exact le_trans (by linarith) (le_abs_self _)
    have hbad_4 : μ.real {ω | η <
        4 * (∑ j : Fin n₁, (S_row ω j) ^ 4) /
          (d_rest ^ 2 * (n₁ : ℝ) * (Real.log (n₁ : ℝ)) ^ 2)} ≤ δ₅ := by
      have hden_pos : 0 < d_rest ^ 2 * (n₁ : ℝ) * (Real.log (n₁ : ℝ)) ^ 2 := by positivity
      have hS_int : Integrable (fun ω ↦ ∑ j : Fin n₁, (S_row ω j) ^ 4) μ :=
        integrable_finsetSum Finset.univ fun j _ ↦ by
          have hrow_Lp := memLp_rowSum_randomMatrixProd hp' (by norm_num : (1 : ℝ) / 2 ≤ 2)
            A' dims' hind_A' hiid_A' hmean_A' hmom_A'_4 j
          have hrow_4 : MemLp (fun ω ↦ S_row ω j) 4 μ := h4_eq ▸ hrow_Lp
          exact (hrow_4.integrable_norm_pow (by decide : 4 ≠ 0)).congr
            (ae_of_all _ fun ω ↦ by
              dsimp only [Real.norm_eq_abs]
              have h4 : |S_row ω j| ^ 4 = (S_row ω j) ^ 4 := by
                calc |S_row ω j| ^ 4 = (|S_row ω j| ^ 2) ^ 2 := by ring
                  _ = ((S_row ω j) ^ 2) ^ 2 := by rw [sq_abs]
                  _ = (S_row ω j) ^ 4 := by ring
              rw [h4])
      have hsum_nn : ∀ ω, 0 ≤ ∑ j : Fin n₁, (S_row ω j) ^ 4 := fun ω ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity
      let thr : ℝ := η * (d_rest ^ 2 * (n₁ : ℝ) * (Real.log (n₁ : ℝ)) ^ 2) / 4
      have hthr_pos : 0 < thr := by positivity
      have hsub4 : {ω | η < 4 * (∑ j : Fin n₁, (S_row ω j) ^ 4) /
            (d_rest ^ 2 * (n₁ : ℝ) * (Real.log (n₁ : ℝ)) ^ 2)} ⊆
          {ω | thr ≤ ∑ j : Fin n₁, (S_row ω j) ^ 4} := fun ω (hω : η < _) ↦ by
        rw [lt_div_iff₀ hden_pos] at hω
        dsimp only [Set.mem_ofPred_eq, thr]
        linarith
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hsum_nn) hS_int thr
      have hint_sum_le : ∫ ω, ∑ j : Fin n₁, (S_row ω j) ^ 4 ∂μ ≤
          C_r4 * (n₁ : ℝ) * d_rest ^ 2 * prodM4' := by
        rw [integral_finsetSum Finset.univ fun j _ ↦ by
          have hrow_Lp := memLp_rowSum_randomMatrixProd hp' (by norm_num : (1 : ℝ) / 2 ≤ 2)
            A' dims' hind_A' hiid_A' hmean_A' hmom_A'_4 j
          have hrow_4 : MemLp (fun ω ↦ S_row ω j) 4 μ := h4_eq ▸ hrow_Lp
          exact (hrow_4.integrable_norm_pow (by decide : 4 ≠ 0)).congr
            (ae_of_all _ fun ω ↦ by
              dsimp only [Real.norm_eq_abs]
              calc |S_row ω j| ^ 4 = (|S_row ω j| ^ 2) ^ 2 := by ring
                _ = ((S_row ω j) ^ 2) ^ 2 := by rw [sq_abs]
                _ = (S_row ω j) ^ 4 := by ring)]
        have hj_le : ∀ j : Fin n₁, ∫ ω, (S_row ω j) ^ 4 ∂μ ≤ C_r4 * d_rest ^ 2 * prodM4' :=
          fun j ↦ by
            have hc := hC_r4 A' dims' (fun s ↦ hdims1 _) hind_A' hiid_A' hmean_A' hmom_A'_4 j
            dsimp only [S_row, P']
            have heq_pow : (fun ω ↦ |∑ k : Fin n_last, randomMatrixProd A' dims' ω j k| ^
                  (2 * (2 : ℝ))) =
                fun ω ↦ (∑ k : Fin n_last, randomMatrixProd A' dims' ω j k) ^ 4 := by
              ext ω
              rw [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              calc |∑ k : Fin n_last, randomMatrixProd A' dims' ω j k| ^ 4
                  = (|∑ k : Fin n_last, randomMatrixProd A' dims' ω j k| ^ 2) ^ 2 := by ring
                _ = ((∑ k : Fin n_last, randomMatrixProd A' dims' ω j k) ^ 2) ^ 2 := by rw [sq_abs]
                _ = (∑ k : Fin n_last, randomMatrixProd A' dims' ω j k) ^ 4 := by ring
            have hd_pow : (∏ r : Fin p', (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) ^ (2 : ℝ) =
                d_rest ^ 2 := Real.rpow_two d_rest
            dsimp only at hc
            rwa [heq_pow, hd_pow] at hc
        calc ∑ j : Fin n₁, ∫ ω, (S_row ω j) ^ 4 ∂μ
            ≤ (Finset.univ : Finset (Fin n₁)).card • (C_r4 * d_rest ^ 2 * prodM4') :=
              Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ hj_le j
          _ = C_r4 * (n₁ : ℝ) * d_rest ^ 2 * prodM4' := by
              simp [nsmul_eq_mul]; ring
      have hprob_le : μ.real {ω | thr ≤ ∑ j : Fin n₁, (S_row ω j) ^ 4} ≤
          (4 * C_r4 * prodM4' / η) * (Real.log (n₁ : ℝ)) ^ (-2 : ℝ) := by
        refine ((le_div_iff₀' hthr_pos).mpr (hmarkov.trans hint_sum_le)).trans_eq ?_
        dsimp only [thr]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogn₁_pos.le,
          Real.rpow_natCast]
        field_simp [hη_pos.ne', hd_rest_pos.ne', hn₁_pos.ne', hlogn₁_pos.ne']
      exact (measureReal_mono hsub4).trans (hprob_le.trans (hN_4 n₁ (hdims_N4 _)).le)
    have hbad_a_sub :
        {ω | ¬ (∑ j : Fin n₁, (a j ω) ^ 2 = (n₁ : ℝ) ∧
          (∀ j : Fin n₁, |a j ω| ≤ (n₁ : ℝ) ^ ((1 : ℝ) / 20)) ∧
          (∑ j : Fin n₁, (a j ω) ^ 4) / ((Real.log (n₁ : ℝ)) ^ 2 * (n₁ : ℝ)) ≤ η)} ⊆
        {ω | V ω < (1 / 2 : ℝ) * d_prod_tail} ∪
          {ω | 2 * √(2 * d_rest * Real.log (n₁ : ℝ)) < rowSupNorm (S_row ω)} ∪
          {ω | η < 4 * (∑ j : Fin n₁, (S_row ω j) ^ 4) /
            (d_rest ^ 2 * (n₁ : ℝ) * (Real.log (n₁ : ℝ)) ^ 2)} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      obtain ⟨⟨hV_ge, hsup_le⟩, h4_le⟩ := hnot
      have hV_div_ge : d_rest / 2 ≤ V ω / (n₁ : ℝ) := by
        rw [hd_tail_eq] at hV_ge
        rw [le_div_iff₀ hn₁_pos]
        linarith
      have hV_pos : 0 < V ω := by linarith
      have hc2 : ∀ j : Fin n₁, |a j ω| ≤ (n₁ : ℝ) ^ ((1 : ℝ) / 20) := fun j ↦ by
        dsimp only [a]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hV_pos h), abs_div,
          abs_of_pos (Real.sqrt_pos.mpr (div_pos hV_pos hn₁_pos))]
        have hnum : |S_row ω j| ≤ 2 * √(2 * d_rest * Real.log (n₁ : ℝ)) :=
          (le_rowSupNorm (S_row ω) j).trans hsup_le
        have hden : √(d_rest / 2) ≤ √(V ω / (n₁ : ℝ)) := Real.sqrt_le_sqrt hV_div_ge
        have hden_pos : 0 < √(d_rest / 2) := Real.sqrt_pos.mpr (by positivity)
        have hdiv_le : |S_row ω j| / √(V ω / (n₁ : ℝ)) ≤
            (2 * √(2 * d_rest * Real.log (n₁ : ℝ))) / √(d_rest / 2) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
        have hsimp : (2 * √(2 * d_rest * Real.log (n₁ : ℝ))) / √(d_rest / 2) =
            4 * √(Real.log (n₁ : ℝ)) := by
          have heq : (2 * d_rest * Real.log (n₁ : ℝ)) / (d_rest / 2) =
              4 * Real.log (n₁ : ℝ) := by
            field_simp [hd_rest_pos.ne']
            ring
          rw [mul_div_assoc, ← Real.sqrt_div (by positivity), heq,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
          ring
        have hrpow_le : 4 * √(Real.log (n₁ : ℝ)) ≤ (n₁ : ℝ) ^ ((1 : ℝ) / 20) := by
          have h1 : 4 * √(Real.log (n₁ : ℝ)) = √(16 * Real.log (n₁ : ℝ)) := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]
          have h2 : √((n₁ : ℝ) ^ ((1 : ℝ) / 10)) = (n₁ : ℝ) ^ ((1 : ℝ) / 20) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn₁_pos.le]
            norm_num
          rw [h1, ← h2]
          exact Real.sqrt_le_sqrt hlog_n₁_bound
        exact hdiv_le.trans (hsimp.le.trans hrpow_le)
      have hc3 : (∑ j : Fin n₁, (a j ω) ^ 4) / ((Real.log (n₁ : ℝ)) ^ 2 * (n₁ : ℝ)) ≤ η := by
        have hden_a_pos : 0 < (Real.log (n₁ : ℝ)) ^ 2 * (n₁ : ℝ) := by positivity
        have hV_div_sq : d_rest ^ 2 / 4 ≤ (V ω / (n₁ : ℝ)) ^ 2 := by
          calc d_rest ^ 2 / 4 = (d_rest / 2) ^ 2 := by ring
            _ ≤ (V ω / (n₁ : ℝ)) ^ 2 := sq_le_sq' (by linarith) hV_div_ge
        have ha4_le : ∀ j : Fin n₁, (a j ω) ^ 4 ≤ 4 * (S_row ω j) ^ 4 / d_rest ^ 2 := fun j ↦ by
          have hsqrt4 : (√(V ω / (n₁ : ℝ))) ^ 4 = (V ω / (n₁ : ℝ)) ^ 2 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (div_pos hV_pos hn₁_pos).le]
          dsimp only [a]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hV_pos h), div_pow, hsqrt4]
          calc (S_row ω j) ^ 4 / (V ω / (n₁ : ℝ)) ^ 2
              ≤ (S_row ω j) ^ 4 / (d_rest ^ 2 / 4) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hV_div_sq
            _ = 4 * (S_row ω j) ^ 4 / d_rest ^ 2 := by ring
        have hsum_a4 : ∑ j : Fin n₁, (a j ω) ^ 4 ≤
            4 * (∑ j : Fin n₁, (S_row ω j) ^ 4) / d_rest ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_le_sum fun j _ ↦ ha4_le j
        calc (∑ j : Fin n₁, (a j ω) ^ 4) / ((Real.log (n₁ : ℝ)) ^ 2 * (n₁ : ℝ))
            ≤ (4 * (∑ j : Fin n₁, (S_row ω j) ^ 4) / d_rest ^ 2) /
                ((Real.log (n₁ : ℝ)) ^ 2 * (n₁ : ℝ)) :=
              div_le_div_of_nonneg_right hsum_a4 hden_a_pos.le
          _ = 4 * (∑ j : Fin n₁, (S_row ω j) ^ 4) /
                (d_rest ^ 2 * (n₁ : ℝ) * (Real.log (n₁ : ℝ)) ^ 2) := by ring
          _ ≤ η := h4_le
      exact hω ⟨ha_sq ω, hc2, hc3⟩
    have hbad_a_le : μ.real {ω | ¬ (∑ j : Fin n₁, (a j ω) ^ 2 = (n₁ : ℝ) ∧
          (∀ j : Fin n₁, |a j ω| ≤ (n₁ : ℝ) ^ ((1 : ℝ) / 20)) ∧
          (∑ j : Fin n₁, (a j ω) ^ 4) / ((Real.log (n₁ : ℝ)) ^ 2 * (n₁ : ℝ)) ≤ η)} ≤
        3 * δ₅ := by
      calc μ.real _
          ≤ μ.real ({ω | V ω < (1 / 2 : ℝ) * d_prod_tail} ∪
              {ω | 2 * √(2 * d_rest * Real.log (n₁ : ℝ)) < rowSupNorm (S_row ω)} ∪
              {ω | η < 4 * (∑ j : Fin n₁, (S_row ω j) ^ 4) /
                (d_rest ^ 2 * (n₁ : ℝ) * (Real.log (n₁ : ℝ)) ^ 2)}) :=
            measureReal_mono hbad_a_sub
        _ ≤ μ.real ({ω | V ω < (1 / 2 : ℝ) * d_prod_tail} ∪
              {ω | 2 * √(2 * d_rest * Real.log (n₁ : ℝ)) < rowSupNorm (S_row ω)}) +
            μ.real {ω | η < 4 * (∑ j : Fin n₁, (S_row ω j) ^ 4) /
              (d_rest ^ 2 * (n₁ : ℝ) * (Real.log (n₁ : ℝ)) ^ 2)} :=
            measureReal_union_le _ _
        _ ≤ (μ.real {ω | V ω < (1 / 2 : ℝ) * d_prod_tail} +
              μ.real {ω | 2 * √(2 * d_rest * Real.log (n₁ : ℝ)) < rowSupNorm (S_row ω)}) +
            μ.real {ω | η < 4 * (∑ j : Fin n₁, (S_row ω j) ^ 4) /
              (d_rest ^ 2 * (n₁ : ℝ) * (Real.log (n₁ : ℝ)) ^ 2)} :=
            add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ (δ₅ + δ₅) + δ₅ := add_le_add (add_le_add hV_low_prob hbad_ih) hbad_4
        _ = 3 * δ₅ := by ring
    have hXa_prob : μ.real {ω | ε₁ ≤ |X_a ω - 1|} ≤ 4 * δ₅ :=
      hrand_md.trans (by linarith)
    calc μ.real {ω | ε ≤ |U_all ω - 1|}
        ≤ μ.real ({ω | ε₁ ≤ |W ω - 1|} ∪ {ω | ε₁ ≤ |X_a ω - 1|}) :=
          measureReal_mono hsub_main
      _ ≤ μ.real {ω | ε₁ ≤ |W ω - 1|} + μ.real {ω | ε₁ ≤ |X_a ω - 1|} :=
          measureReal_union_le _ _
      _ ≤ δ₅ + 4 * δ₅ := add_le_add hW_prob hXa_prob
      _ = δ := by dsimp only [δ₅]; ring

/-- **Theorem `t.P1` (Products Ending with All-Ones, Varying Outer Column Dimension)**:
for `p ≥ 1`, independent families `A` of i.i.d. centered unit-variance random variables with finite
fourth moment, and any positive column-dimension function `m : (Fin (p + 1) → ℕ) → ℕ`
(`1 ≤ m dims`),
`m⁻¹ * (2 * n₁ ⋯ n_p * log n₀)^(-1/2) * ‖randomMatrixProd A dims ω * ones n_p m‖`
converges in probability to `1` along balanced dimension regimes `n₀ ≍ ⋯ ≍ n_p → ∞`. -/
theorem tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm_fun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p)
    {A : Fin p → ℕ → ℕ → Ω → ℝ}
    {m : (Fin (p + 1) → ℕ) → ℕ} (hm : ∀ dims, 1 ≤ m dims)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) 4 μ) :
    TendstoInProbBalanced μ
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (m dims : ℝ)⁻¹ *
          (2 * (∏ r : Fin p, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
            Real.log (dims ⟨0, Nat.zero_lt_succ p⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖randomMatrixProd A dims ω * ones (dims ⟨p, Nat.lt_succ_self p⟩) (m dims)‖)
      (fun _ ↦ 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  exact tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm_aux k hm hindep hiid hmean hvar hmom

/-- **Theorem `t.P1` (Products Ending with All-Ones)**:
for `p ≥ 1`, independent families `A` of i.i.d. centered unit-variance random variables with finite
fourth moment, and `1 ≤ m`,
`m⁻¹ * (2 * n₁ ⋯ n_p * log n₀)^(-1/2) * ‖randomMatrixProd A dims ω * ones n_p m‖`
converges in probability to `1` along balanced dimension regimes `n₀ ≍ ⋯ ≍ n_p → ∞`. -/
theorem tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p)
    {A : Fin p → ℕ → ℕ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) 4 μ) :
    TendstoInProbBalanced μ
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (m : ℝ)⁻¹ *
          (2 * (∏ r : Fin p, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
            Real.log (dims ⟨0, Nat.zero_lt_succ p⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖randomMatrixProd A dims ω * ones (dims ⟨p, Nat.lt_succ_self p⟩) m‖)
      (fun _ ↦ 1) :=
  tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm_fun hp (fun _ ↦ hm)
    hindep hiid hmean hvar hmom

end RightOnesProducts

/-! ### 3. Intended-Domain Standard Gaussian Witness -/

section GaussianWitness

/-- Intended-domain joint non-vacuity witness for
`tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm`: for every `p ≥ 1` and `m ≥ 1`, the
infinite product of standard Gaussian distributions `gaussianReal 0 1` on
`Ω = (Fin p × ℕ × ℕ) → ℝ` carries an array `A : Fin p → ℕ → ℕ → Ω → ℝ` of mutually independent
standard Gaussian entries jointly satisfying all hypotheses of
`tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm`. -/
theorem exists_gaussian_rightOnes_randomMatrixProd_witness
    {p : ℕ} (hp : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Fin p → ℕ → ℕ → Ω → ℝ),
      (∀ r i j, HasLaw (A r i j) (gaussianReal 0 1) μ) ∧
      iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ ∧
      (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) ∧
      (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) ∧
      (∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1) ∧
      (∀ r, MemLp (A r 0 0) 4 μ) ∧
      TendstoInProbBalanced μ
        (fun (dims : Fin (p + 1) → ℕ) ω ↦
          (m : ℝ)⁻¹ *
            (2 * (∏ r : Fin p, (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) *
              Real.log (dims ⟨0, Nat.zero_lt_succ p⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
            ‖randomMatrixProd A dims ω * ones (dims ⟨p, Nat.lt_succ_self p⟩) m‖)
        (fun _ ↦ 1) := by
  let Ω : Type := (Fin p × ℕ × ℕ) → ℝ
  let μ : Measure Ω := Measure.infinitePi fun _ : Fin p × ℕ × ℕ ↦ gaussianReal 0 1
  let A : Fin p → ℕ → ℕ → Ω → ℝ := fun r i j ω ↦ ω (r, i, j)
  refine ⟨Ω, inferInstance, μ, inferInstance, A, ?_⟩
  have hlaw : ∀ r i j, HasLaw (A r i j) (gaussianReal 0 1) μ := fun r i j ↦
    (measurePreserving_eval_infinitePi
      (fun _ : Fin p × ℕ × ℕ ↦ gaussianReal 0 1) (r, i, j)).hasLaw
  have hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ :=
    iIndepFun_infinitePi (P := fun _ : Fin p × ℕ × ℕ ↦ gaussianReal 0 1)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ := fun r i j ↦
    ⟨(hlaw r i j).aemeasurable, (hlaw r 0 0).aemeasurable,
      (hlaw r i j).map_eq.trans (hlaw r 0 0).map_eq.symm⟩
  have hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0 := fun r ↦
    (hlaw r 0 0).integral_eq.trans integral_id_gaussianReal
  have hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1 := fun r ↦ by
    have hsq := (hlaw r 0 0).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      ((memLp_id_gaussianReal 2).integrable_sq.aestronglyMeasurable)
    have hval : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      rw [TauCeti.Probability.integral_sq_gaussianReal]
      norm_num
    exact hsq.trans hval
  have hmom : ∀ r, MemLp (A r 0 0) 4 μ := fun r ↦
    (hlaw r 0 0).memLp (memLp_id_gaussianReal 4)
  exact ⟨hlaw, hindep, hiid, hmean, hvar, hmom,
    tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm hp hm hindep hiid hmean hvar hmom⟩

end GaussianWitness

/-! ### 4. Iterated Operator-Norm Decomposition for Alternating Products (`\label{l.decomp}`) -/

section AlternatingOnesProducts

/-- Alternating product $B_0 \mathbf{1}_{c_0, r_1} B_1 \cdots \mathbf{1}_{c_{k-1}, r_k} B_k$
of `k + 1` compatible real matrices `B r : Matrix (Fin (rowDim r)) (Fin (colDim r)) ℝ` separated
by internal all-ones matrices `ones (colDim r) (rowDim r.succ)`. -/
def altOnesProd : {k : ℕ} → {rowDim colDim : Fin (k + 1) → ℕ} →
    ((r : Fin (k + 1)) → Matrix (Fin (rowDim r)) (Fin (colDim r)) ℝ) →
    Matrix (Fin (rowDim ⟨0, Nat.zero_lt_succ k⟩))
      (Fin (colDim ⟨k, Nat.lt_succ_self k⟩)) ℝ
  | 0, _, _, B => B ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, rowDim, colDim, B =>
      altOnesProd (k := k)
        (rowDim := fun r ↦ rowDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
        (colDim := fun r ↦ colDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
        (fun r ↦ B ⟨r.1, Nat.lt_succ_of_lt r.2⟩) *
      ones (colDim ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
        (rowDim ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) *
      B ⟨k + 1, Nat.lt_succ_self (k + 1)⟩

theorem altOnesProd_def {k : ℕ} {rowDim colDim : Fin (k + 1) → ℕ}
    (B : (r : Fin (k + 1)) → Matrix (Fin (rowDim r)) (Fin (colDim r)) ℝ) :
    altOnesProd B =
      match k, rowDim, colDim, B with
      | 0, _, _, B => B ⟨0, Nat.zero_lt_succ 0⟩
      | k + 1, rowDim, colDim, B =>
          altOnesProd (k := k)
            (rowDim := fun r ↦ rowDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
            (colDim := fun r ↦ colDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
            (fun r ↦ B ⟨r.1, Nat.lt_succ_of_lt r.2⟩) *
          ones (colDim ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
            (rowDim ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) *
          B ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
  cases k <;> rfl

@[simp, grind =]
theorem altOnesProd_zero {rowDim colDim : Fin 1 → ℕ}
    (B : (r : Fin 1) → Matrix (Fin (rowDim r)) (Fin (colDim r)) ℝ) :
    altOnesProd B = B 0 := by
  rfl

theorem altOnesProd_succ {k : ℕ} {rowDim colDim : Fin (k + 2) → ℕ}
    (B : (r : Fin (k + 2)) → Matrix (Fin (rowDim r)) (Fin (colDim r)) ℝ) :
    altOnesProd B =
      altOnesProd (k := k)
        (rowDim := fun r ↦ rowDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
        (colDim := fun r ↦ colDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
        (fun r ↦ B ⟨r.1, Nat.lt_succ_of_lt r.2⟩) *
      ones (colDim ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
        (rowDim ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) *
      B ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
  rfl

private lemma norm_doubleOnes_congr {m : ℕ} {rowDim colDim : Fin m → ℕ}
    (B : (r : Fin m) → Matrix (Fin (rowDim r)) (Fin (colDim r)) ℝ)
    {i i' j j' : Fin m} (hi : i = i') (hj : j = j') :
    ‖ones (rowDim i) (rowDim i) * B i * ones (colDim i) (rowDim j)‖ =
      ‖ones (rowDim i') (rowDim i') * B i' * ones (colDim i') (rowDim j')‖ := by
  subst hi hj; rfl

private lemma prod_inv_rowDim_succ {n : ℕ} (rowDim : Fin (n + 1 + 2) → ℕ) :
    (rowDim ⟨n + 1 + 1, Nat.lt_succ_self (n + 1 + 1)⟩ : ℝ)⁻¹ *
      (∏ r : Fin (n + 1), (rowDim ⟨r.succ.1, Nat.lt_succ_of_lt r.succ.2⟩ : ℝ)⁻¹) =
    ∏ r : Fin (n + 2), (rowDim r.succ : ℝ)⁻¹ := by
  rw [Fin.prod_univ_castSucc (n := n + 1), mul_comm]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun _ _ ↦ congrArg (fun x ↦ (rowDim x : ℝ)⁻¹) (Fin.ext rfl))
    (congrArg (fun x ↦ (rowDim x : ℝ)⁻¹) (Fin.ext rfl))

private lemma linfty_opNorm_altOnesProd_mul_ones :
    ∀ {n : ℕ} {rowDim colDim : Fin (n + 2) → ℕ},
      (∀ r : Fin (n + 1), 1 ≤ rowDim r.succ) →
      (B : (r : Fin (n + 2)) → Matrix (Fin (rowDim r)) (Fin (colDim r)) ℝ) →
      ∀ q : ℕ,
        ‖altOnesProd B * ones (colDim ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) q‖ =
          (∏ r : Fin (n + 1), (rowDim r.succ : ℝ)⁻¹) *
            ‖B ⟨0, Nat.zero_lt_succ (n + 1)⟩ *
              ones (colDim ⟨0, Nat.zero_lt_succ (n + 1)⟩)
                (rowDim ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)‖ *
            (∏ r : Fin n,
              ‖ones (rowDim r.castSucc.succ) (rowDim r.castSucc.succ) *
                B r.castSucc.succ *
                ones (colDim r.castSucc.succ) (rowDim r.succ.succ)‖) *
            ‖ones (rowDim ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
                (rowDim ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) *
              B ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ *
              ones (colDim ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) q‖
  | 0, rowDim, colDim, hrow, B, q => by
      have hrow1 : 1 ≤ rowDim ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩ :=
        hrow ⟨0, Nat.zero_lt_succ 0⟩
      rw [altOnesProd_succ, Matrix.mul_assoc, linfty_opNorm_mul_ones_mul hrow1,
        ← Matrix.mul_assoc (ones _ _) (B _) (ones _ _)]
      have hprod : (∏ r : Fin (0 + 1), (rowDim r.succ : ℝ)⁻¹) =
          (rowDim ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩ : ℝ)⁻¹ := by
        rw [Fin.prod_univ_one]; rfl
      rw [altOnesProd_zero, hprod, Fin.prod_univ_zero, mul_one]
      rfl
  | n + 1, rowDim, colDim, hrow, B, q => by
      let rowDim' : Fin (n + 2) → ℕ := fun r ↦ rowDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩
      let colDim' : Fin (n + 2) → ℕ := fun r ↦ colDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩
      let B' : (r : Fin (n + 2)) → Matrix (Fin (rowDim' r)) (Fin (colDim' r)) ℝ :=
        fun r ↦ B ⟨r.1, Nat.lt_succ_of_lt r.2⟩
      have hrow' : ∀ r : Fin (n + 1), 1 ≤ rowDim' r.succ := fun r ↦ hrow r.castSucc
      have hsub := linfty_opNorm_altOnesProd_mul_ones hrow' B'
        (rowDim ⟨n + 1 + 1, Nat.lt_succ_self (n + 1 + 1)⟩)
      have hrow_last : 1 ≤ rowDim ⟨n + 1 + 1, Nat.lt_succ_self (n + 1 + 1)⟩ :=
        hrow ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      rw [altOnesProd_succ, Matrix.mul_assoc, linfty_opNorm_mul_ones_mul hrow_last,
        ← Matrix.mul_assoc (ones _ _) (B _) (ones _ _)]
      have hprod_mid :
          (∏ r : Fin n,
              ‖ones (rowDim' r.castSucc.succ) (rowDim' r.castSucc.succ) *
                B' r.castSucc.succ *
                ones (colDim' r.castSucc.succ) (rowDim' r.succ.succ)‖) *
            ‖ones (rowDim' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
                (rowDim' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) *
              B' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ *
              ones (colDim' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
                (rowDim ⟨n + 1 + 1, Nat.lt_succ_self (n + 1 + 1)⟩)‖ =
          ∏ r : Fin (n + 1),
            ‖ones (rowDim r.castSucc.succ) (rowDim r.castSucc.succ) *
              B r.castSucc.succ *
              ones (colDim r.castSucc.succ) (rowDim r.succ.succ)‖ := by
        rw [Fin.prod_univ_castSucc (n := n)]
        exact congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun r _ ↦ norm_doubleOnes_congr B (Fin.ext rfl) (Fin.ext rfl))
          (norm_doubleOnes_congr B (Fin.ext rfl) (Fin.ext rfl))
      have hleft :
          ‖B' ⟨0, Nat.zero_lt_succ (n + 1)⟩ *
            ones (colDim' ⟨0, Nat.zero_lt_succ (n + 1)⟩)
              (rowDim' ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)‖ =
          ‖B ⟨0, Nat.zero_lt_succ (n + 2)⟩ *
            ones (colDim ⟨0, Nat.zero_lt_succ (n + 2)⟩)
              (rowDim ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (n + 1))⟩)‖ := rfl
      have hreassoc : ∀ a b c d e f : ℝ,
          a * (b * c * d * e) * f = (a * b) * c * (d * e) * f := fun _ _ _ _ _ _ ↦ by ring
      rw [hsub, hreassoc, hprod_mid, hleft]
      dsimp only [rowDim']
      rw [prod_inv_rowDim_succ rowDim]

/-- **Iterated `\label{l.decomp}`**: for `k ≥ 1`, the $\ell^\infty \to \ell^\infty$ operator norm
of an alternating product `altOnesProd B` of `k + 1` matrices joined by internal `ones`
factors into the left-end norm `‖B₀ * ones‖`, the `k - 1` internal double-ones norms
`‖ones * Bᵣ * ones‖`, and the right-end norm `‖ones * Bₖ‖`, scaled by the product of the inverse
internal row dimensions. -/
theorem linfty_opNorm_altOnesProd
    {k : ℕ} (hk : 1 ≤ k) {rowDim colDim : Fin (k + 1) → ℕ}
    (hrow : ∀ r : Fin k, 1 ≤ rowDim r.succ)
    (B : (r : Fin (k + 1)) → Matrix (Fin (rowDim r)) (Fin (colDim r)) ℝ) :
    ‖altOnesProd B‖ =
      (∏ r : Fin k, (rowDim r.succ : ℝ)⁻¹) *
        ‖B ⟨0, Nat.zero_lt_succ k⟩ *
          ones (colDim ⟨0, Nat.zero_lt_succ k⟩) (rowDim ⟨1, Nat.lt_succ_of_le hk⟩)‖ *
        (∏ r : Fin (k - 1),
          ‖ones (rowDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩)
              (rowDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩) *
            B ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩ *
            ones (colDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩)
              (rowDim ⟨r.1 + 2, Nat.succ_lt_succ (Nat.add_lt_of_lt_sub r.2)⟩)‖) *
        ‖ones (rowDim ⟨k, Nat.lt_succ_self k⟩) (rowDim ⟨k, Nat.lt_succ_self k⟩) *
          B ⟨k, Nat.lt_succ_self k⟩‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases n with
  | zero =>
    have hrow1 : 1 ≤ rowDim ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩ :=
      hrow ⟨0, Nat.zero_lt_succ 0⟩
    rw [altOnesProd_succ, linfty_opNorm_mul_ones_mul hrow1]
    have hprod1 : (∏ r : Fin (0 + 1), (rowDim r.succ : ℝ)⁻¹) =
        (rowDim ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩ : ℝ)⁻¹ := by
      rw [Fin.prod_univ_one]; rfl
    have hprod0 : (∏ r : Fin (0 + 1 - 1),
        ‖ones (rowDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩)
            (rowDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩) *
          B ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩ *
          ones (colDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩)
            (rowDim ⟨r.1 + 2, Nat.succ_lt_succ (Nat.add_lt_of_lt_sub r.2)⟩)‖) = 1 := by
      rw [Fin.prod_univ_zero]
    rw [altOnesProd_zero, hprod1, hprod0, mul_one]
    rfl
  | succ n =>
    let rowDim' : Fin (n + 2) → ℕ := fun r ↦ rowDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩
    let colDim' : Fin (n + 2) → ℕ := fun r ↦ colDim ⟨r.1, Nat.lt_succ_of_lt r.2⟩
    let B' : (r : Fin (n + 2)) → Matrix (Fin (rowDim' r)) (Fin (colDim' r)) ℝ :=
      fun r ↦ B ⟨r.1, Nat.lt_succ_of_lt r.2⟩
    have hrow' : ∀ r : Fin (n + 1), 1 ≤ rowDim' r.succ := fun r ↦ hrow r.castSucc
    have hsub := linfty_opNorm_altOnesProd_mul_ones hrow' B'
      (rowDim ⟨n + 1 + 1, Nat.lt_succ_self (n + 1 + 1)⟩)
    have hrow_last : 1 ≤ rowDim ⟨n + 1 + 1, Nat.lt_succ_self (n + 1 + 1)⟩ :=
      hrow ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    rw [altOnesProd_succ, linfty_opNorm_mul_ones_mul hrow_last]
    have hmid :
        (∏ r : Fin n,
            ‖ones (rowDim' r.castSucc.succ) (rowDim' r.castSucc.succ) *
              B' r.castSucc.succ *
              ones (colDim' r.castSucc.succ) (rowDim' r.succ.succ)‖) *
          ‖ones (rowDim' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
              (rowDim' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) *
            B' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ *
            ones (colDim' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
              (rowDim ⟨n + 1 + 1, Nat.lt_succ_self (n + 1 + 1)⟩)‖ =
        ∏ r : Fin ((n + 1) + 1 - 1),
          ‖ones (rowDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩)
              (rowDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩) *
            B ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩ *
            ones (colDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩)
              (rowDim ⟨r.1 + 2, Nat.succ_lt_succ (Nat.add_lt_of_lt_sub r.2)⟩)‖ := by
      symm
      change (∏ r : Fin (n + 1),
          ‖ones (rowDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩)
              (rowDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩) *
            B ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩ *
            ones (colDim ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.2)⟩)
              (rowDim ⟨r.1 + 2, Nat.succ_lt_succ (Nat.add_lt_of_lt_sub r.2)⟩)‖) = _
      rw [Fin.prod_univ_castSucc (n := n)]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun r _ ↦ norm_doubleOnes_congr B (Fin.ext rfl) (Fin.ext rfl))
        (norm_doubleOnes_congr B (Fin.ext rfl) (Fin.ext rfl))
    have hleft :
        ‖B' ⟨0, Nat.zero_lt_succ (n + 1)⟩ *
          ones (colDim' ⟨0, Nat.zero_lt_succ (n + 1)⟩)
            (rowDim' ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)‖ =
        ‖B ⟨0, Nat.zero_lt_succ (n + 1 + 1)⟩ *
          ones (colDim ⟨0, Nat.zero_lt_succ (n + 1 + 1)⟩)
            (rowDim ⟨1, Nat.lt_succ_of_le hk⟩)‖ := rfl
    have hreassoc : ∀ a b c d e f : ℝ,
        a * (b * c * d * e) * f = (a * b) * c * (d * e) * f := fun _ _ _ _ _ _ ↦ by ring
    rw [hsub, hreassoc, hmid, hleft]
    dsimp only [rowDim']
    rw [prod_inv_rowDim_succ rowDim]

end AlternatingOnesProducts

end Papers.arxiv_2502_06711
