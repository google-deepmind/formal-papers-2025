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

import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2502_06711.BilinearConcentration
import Papers.arxiv_2502_06711.GaussianApprox
import Papers.arxiv_2502_06711.ProductColRowConcentration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Products of Random Matrices Preceded by an All-Ones Matrix

This module establishes the asymptotic $\sqrt{2 / \pi}$ law in probability along balanced dimension
regimes for the $\ell^\infty \to \ell^\infty$ operator norm of products of independent random
matrices with independent and identically distributed centered unit-variance entries preceded on the
left by an all-ones matrix $\mathbf{1}_{m, n_0}$:

1. In the single-matrix case (`p = 1`), finite unit variance alone suffices.
2. For general products of `p ≥ 1` random matrices whose entries admit a finite moment of order
   `2 * α` (`α > 1`), $n_p^{-1} (n_0 \cdots n_{p-1})^{-1/2} \|\mathbf{1}_{m, n_0} P\|$ converges in
   probability to $\sqrt{2 / \pi}$, uniformly for arbitrary positive row counts `m ≥ 1`.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `tendstoInProbBalanced_ones_mul_single_opNorm`,
  `tendstoInProbBalanced_ones_mul_single_opNorm_const`: balanced convergence in probability of
  $n_1^{-1} n_0^{-1/2} \|\mathbf{1}_{m, n_0} A\|$ to $\sqrt{2 / \pi}$ under unit variance alone.
* `tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm_fun`,
  `tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm`: balanced convergence in probability of
  $n_p^{-1} (n_0 \cdots n_{p-1})^{-1/2} \|\mathbf{1}_{m, n_0} P\|$ to $\sqrt{2 / \pi}$ for `p ≥ 1`
  and `α > 1`.
* `exists_gaussian_leftOnes_randomMatrixProd_witness`: intended-domain standard Gaussian
  random-matrix product witness jointly satisfying all hypotheses of
  `tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm`.

## Source correspondence

In `matrix_norms.tex` (`\label{s.1P}`):
* `\label{p.1A}` (lines 1233--1254):
  `tendstoInProbBalanced_ones_mul_single_opNorm`,
  `tendstoInProbBalanced_ones_mul_single_opNorm_const`.
* `\label{t.1P}`, `\label{e.1P}`, `\label{r.triv}` (lines 274--289, 1258--1282):
  `tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm_fun`,
  `tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2502_06711

/-! ### 1. Second-Moment, Multi-Index Probability, and Half-Normal Limit Helpers -/

section Helpers

private lemma memLp_two_of_integral_sq_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hvar : ∫ ω, (X ω) ^ 2 ∂μ = 1) :
    MemLp X 2 μ ∧ MemLp X (ENNReal.ofReal 2) μ := by
  have hsq_int : Integrable (fun ω ↦ (X ω) ^ 2) μ := by
    by_contra hnot
    have h0 : ∫ ω, (X ω) ^ 2 ∂μ = 0 := integral_undef hnot
    linarith
  have habs2 : Integrable (fun ω ↦ |X ω| ^ (2 : ℝ)) μ :=
    hsq_int.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
  have hof2 : MemLp X (ENNReal.ofReal 2) μ := memLp_of_integrable_abs_rpow two_pos hX habs2
  have h2 : MemLp X 2 μ := by rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hof2
  exact ⟨h2, hof2⟩

private lemma tendsto_eval_atTop {k : ℕ} (q : Fin k) :
    Tendsto (fun dims : Fin k → ℕ ↦ dims q) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨fun _ ↦ N, fun _ hdims ↦ hdims q⟩

private lemma eventually_forall_ge_atTop {k : ℕ} (N : ℕ) :
    ∀ᶠ dims : Fin k → ℕ in atTop, ∀ q, N ≤ dims q :=
  eventually_atTop.mpr ⟨fun _ ↦ N, fun _ h ↦ h⟩

private lemma tendsto_rpow_neg_eval_atTop {k : ℕ} (q : Fin k) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun dims : Fin k → ℕ ↦ (dims q : ℝ) ^ (-γ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hγ).comp (tendsto_natCast_atTop_atTop.comp (tendsto_eval_atTop q))

private lemma tendsto_sum_zero {α ι : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i₀ t hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    simpa only [add_zero] using (hf i₀ (Finset.mem_insert_self i₀ t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendstoInProbBalanced_of_tendsto_prob_atTop
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {U : (Fin k → ℕ) → Ω → ℝ} {X : Ω → ℝ}
    (h : ∀ ε > 0, Tendsto (fun dims : Fin k → ℕ ↦ μ.real {ω | ε ≤ |U dims ω - X ω|})
      atTop (𝓝 0)) :
    TendstoInProbBalanced μ U X := by
  rw [tendstoInProbBalanced_iff]
  intro _ ε hε δ hδ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((tendsto_order.mp (h ε hε)).2 δ hδ)
  refine ⟨Finset.univ.sup n₀, fun dims hdims _ ↦ ?_⟩
  exact (hn₀ dims fun q ↦ (Finset.le_sup (Finset.mem_univ q)).trans (hdims q)).le

private lemma tendstoInProbBalanced_of_tendsto_deterministic
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ}
    {c : (Fin k → ℕ) → ℝ} {L : ℝ} (hc : Tendsto c atTop (𝓝 L)) :
    TendstoInProbBalanced μ (fun dims _ ↦ c dims) (fun _ ↦ L) := by
  rw [tendstoInProbBalanced_iff]
  intro _ ε hε _ hδ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc ε hε)
  refine ⟨Finset.univ.sup n₀, fun dims hdims _ ↦ ?_⟩
  have hlt : |c dims - L| < ε := by
    simpa only [Real.dist_eq] using
      hn₀ dims fun q ↦ (Finset.le_sup (Finset.mem_univ q)).trans (hdims q)
  have hempty : {ω : Ω | ε ≤ |c dims - L|} = ∅ := by ext ω; simp [hlt.not_ge]
  rw [hempty, measureReal_empty]
  exact hδ.le

private lemma integral_abs_weighted_col_eq_col0
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (a : Fin d → ℝ) {B : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ) (k : ℕ) :
    ∫ ω, |∑ j : Fin d, a j * B j.1 k ω| ∂μ =
      ∫ ω, |∑ j : Fin d, a j * B j.1 0 ω| ∂μ := by
  have hB_ae : ∀ i j, AEMeasurable (B i j) μ := fun i j ↦ (hiid i j).aemeasurable_fst
  let colMap : ℕ → Ω → Fin d → ℝ := fun l ω j ↦ B j.1 l ω
  have hcol_ae : ∀ l, AEMeasurable (colMap l) μ := fun l ↦
    aemeasurable_pi_iff.mpr fun j ↦ hB_ae j.1 l
  have hmap_eq : ∀ l, μ.map (colMap l) = Measure.pi (fun _ : Fin d ↦ μ.map (B 0 0)) := fun l ↦ by
    have hind_l : iIndepFun (fun j : Fin d ↦ B j.1 l) μ :=
      hindep.precomp (g := fun j : Fin d ↦ (j.1, l))
        fun _ _ h ↦ Fin.ext (Prod.mk.inj h).1
    have hpi := hind_l.map_fun_eq_pi_map fun (j : Fin d) ↦ hB_ae j.1 l
    have heq : (fun j : Fin d ↦ μ.map (B j.1 l)) = fun _ : Fin d ↦ μ.map (B 0 0) :=
      funext fun j ↦ (hiid j.1 l).map_eq
    rwa [heq] at hpi
  let g : (Fin d → ℝ) → ℝ := fun v ↦ |∑ j : Fin d, a j * v j|
  have hg_meas : Measurable g :=
    continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
  calc ∫ ω, |∑ j : Fin d, a j * B j.1 k ω| ∂μ
      = ∫ v, g v ∂(μ.map (colMap k)) :=
        (integral_map (hcol_ae k) hg_meas.aestronglyMeasurable).symm
    _ = ∫ v, g v ∂(μ.map (colMap 0)) := by rw [hmap_eq k, hmap_eq 0]
    _ = ∫ ω, |∑ j : Fin d, a j * B j.1 0 ω| ∂μ :=
        integral_map (hcol_ae 0) hg_meas.aestronglyMeasurable

private lemma tendsto_inv_sqrt_integral_abs_sum_range
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hiid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hvar : ∫ ω, (X 0 ω) ^ 2 ∂μ = 1) :
    Tendsto (fun n₀ : ℕ ↦ (n₀ : ℝ) ^ (-(1 / 2 : ℝ)) * ∫ ω, |∑ i ∈ Finset.range n₀, X i ω| ∂μ)
      atTop (𝓝 (√(2 / Real.pi))) := by
  have hX0_L2 : MemLp (X 0) 2 μ :=
    (memLp_two_of_integral_sq_eq_one (hiid 0).aemeasurable_fst hvar).1
  have hX_L2 : ∀ i, MemLp (X i) 2 μ := fun i ↦ (hiid i).symm.memLp_snd hX0_L2
  let Y : ℕ → Ω → ℝ := fun n₀ ω ↦ (√(n₀ : ℝ))⁻¹ * ∑ i ∈ Finset.range n₀, X i ω
  have hid_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum hid_law
    hmean hvar hindep hiid
  have hL2_unif : ∃ C : ℝ, ∀ᶠ n₀ : ℕ in atTop,
      Integrable (fun ω ↦ |Y n₀ ω| ^ (2 : ℝ)) μ ∧ ∫ ω, |Y n₀ ω| ^ (2 : ℝ) ∂μ ≤ C := by
    refine ⟨1, eventually_ge_atTop 1 |>.mono fun n₀ hn₀ ↦ ?_⟩
    have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
    have hY_Lp : MemLp (Y n₀) 2 μ :=
      (memLp_finsetSum (Finset.range n₀) fun i _ ↦ hX_L2 i).const_mul _
    have hint_sq : Integrable (fun ω ↦ (Y n₀ ω) ^ 2) μ := hY_Lp.integrable_sq
    have heq_rpow : (fun ω ↦ |Y n₀ ω| ^ (2 : ℝ)) = fun ω ↦ (Y n₀ ω) ^ 2 := by
      ext ω; rw [Real.rpow_two, sq_abs]
    refine ⟨heq_rpow ▸ hint_sq, ?_⟩
    rw [heq_rpow]
    have hmul_sq : (fun ω ↦ (Y n₀ ω) ^ 2) =
        fun ω ↦ ((√(n₀ : ℝ))⁻¹) ^ 2 * (∑ i ∈ Finset.range n₀, X i ω) ^ 2 := by
      ext ω; dsimp only [Y]; ring
    rw [hmul_sq, integral_const_mul,
      integral_sq_sum_of_iIndepFun (Finset.range n₀) hindep
        (fun i _ ↦ (hiid i).integral_eq.trans hmean) (fun i _ ↦ hX_L2 i)]
    have hsum_var : (∑ i ∈ Finset.range n₀, ∫ ω, (X i ω) ^ 2 ∂μ) = (n₀ : ℝ) := by
      have hv : ∀ i, ∫ ω, (X i ω) ^ 2 ∂μ = 1 := fun i ↦ (hiid i).sq.integral_eq.trans hvar
      simp [hv]
    rw [hsum_var, inv_pow, Real.sq_sqrt hn₀_pos.le, inv_mul_cancel₀ hn₀_pos.ne']
  have hmom_conv :=
    ProbabilityTheory.tendsto_integral_abs_rpow_gaussianReal_of_tendstoInDistribution
      (p := 1) (q := 2) zero_lt_one one_lt_two hclt hid_law hL2_unif
  have hgauss : ∫ x, |x| ^ (1 : ℝ) ∂gaussianReal 0 1 = √(2 / Real.pi) := by
    simp_rw [Real.rpow_one]
    simpa using TauCeti.Probability.integral_abs_gaussianReal 1
  rw [hgauss] at hmom_conv
  refine hmom_conv.congr fun n₀ ↦ ?_
  simp_rw [Real.rpow_one]
  have hscale : (√(n₀ : ℝ))⁻¹ = (n₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n₀)]
  have hnn : 0 ≤ (n₀ : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n₀) _
  simp_rw [hscale, abs_mul, abs_of_nonneg hnn]
  rw [integral_const_mul]

private lemma abs_sqrt_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |√x - 1| ≤ |x - 1| := by
  have hge1 : 1 ≤ √x + 1 := by linarith [Real.sqrt_nonneg x]
  have hprod : (√x - 1) * (√x + 1) = x - 1 := by nlinarith [Real.sq_sqrt hx]
  calc |√x - 1| = |√x - 1| * 1 := (mul_one _).symm
    _ ≤ |√x - 1| * |√x + 1| :=
        mul_le_mul_of_nonneg_left (hge1.trans (le_abs_self _)) (abs_nonneg _)
    _ = |(√x - 1) * (√x + 1)| := (abs_mul _ _).symm
    _ = |x - 1| := by rw [hprod]

end Helpers

/-! ### 2. Single Random Matrix Preceded by an All-Ones Matrix -/

section SingleMatrixLeftOnes

/-- **Single Matrix Left-Multiplied by All-Ones**:
for an independent and identically distributed centered unit-variance array `A : ℕ → ℕ → Ω → ℝ` and
any positive row-dimension function `m : (Fin 2 → ℕ) → ℕ` (`1 ≤ m dims`),
`n₁⁻¹ * n₀ ^ (-1 / 2) * ‖ones (m dims) n₀ * submatrixFin (A · · ω) n₀ n₁‖` converges in probability
to `√(2 / π)` along balanced regimes $n_0 \asymp n_1 \to \infty$. -/
theorem tendstoInProbBalanced_ones_mul_single_opNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → ℕ → Ω → ℝ} {m : (Fin 2 → ℕ) → ℕ} (hm : ∀ dims, 1 ≤ m dims)
    (hindep : iIndepFun (Function.uncurry A) μ)
    (hiid : ∀ i j, IdentDistrib (A i j) (A 0 0) μ μ)
    (hmean : ∫ ω, A 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (A 0 0 ω) ^ 2 ∂μ = 1) :
    TendstoInProbBalanced μ
      (fun (dims : Fin 2 → ℕ) ω ↦
        (dims 1 : ℝ)⁻¹ * (dims 0 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ‖ones (m dims) (dims 0) * submatrixFin (fun i j ↦ A i j ω) (dims 0) (dims 1)‖)
      (fun _ ↦ √(2 / Real.pi)) := by
  obtain ⟨hmom2, hmom_of2⟩ :=
    memLp_two_of_integral_sq_eq_one (hiid 0 0).aemeasurable_fst hvar
  let X : (Fin 2 → ℕ) → Ω → ℝ := fun dims ω ↦
    ∑ j : Fin (dims 1), |∑ i : Fin (dims 0), A i.1 j.1 ω|
  let scale : (Fin 2 → ℕ) → ℝ := fun dims ↦ (dims 1 : ℝ)⁻¹ * (dims 0 : ℝ) ^ (-(1 / 2 : ℝ))
  let fluct : (Fin 2 → ℕ) → Ω → ℝ := fun dims ω ↦
    scale dims * (X dims ω - ∫ ω', X dims ω' ∂μ)
  let detTerm : (Fin 2 → ℕ) → ℝ := fun dims ↦
    (dims 0 : ℝ) ^ (-(1 / 2 : ℝ)) * ∫ ω, |∑ i ∈ Finset.range (dims 0), A i 0 ω| ∂μ
  have hfluct_zero : TendstoInProbBalanced μ fluct (fun _ ↦ 0) := by
    refine tendstoInProbBalanced_zero_of_rpow_bound (q₀ := 1) (r := 2) (γ := 1)
      two_pos one_pos fun _ ↦ ⟨84, 1, fun dims hdims _ ↦ ?_⟩
    have hn0_pos : (0 : ℝ) < dims 0 := Nat.cast_pos.mpr (hdims 0)
    have hn1_pos : (0 : ℝ) < dims 1 := Nat.cast_pos.mpr (hdims 1)
    have hX_Lp : MemLp (X dims) 2 μ :=
      memLp_finsetSum Finset.univ fun j _ ↦
        (memLp_finsetSum Finset.univ fun i _ ↦
          (hiid i.1 j.1).symm.memLp_snd hmom2).norm.ae_eq
          (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
    have hfluct_Lp : MemLp (fluct dims) 2 μ :=
      (hX_Lp.sub (memLp_const _)).const_mul (scale dims)
    have hsq_eq : (fun ω ↦ |fluct dims ω| ^ (2 : ℝ)) =
        fun ω ↦ (scale dims) ^ 2 * |X dims ω - ∫ ω', X dims ω' ∂μ| ^ (2 * (1 : ℝ)) := by
      ext ω; dsimp only [fluct]
      rw [mul_one, Real.rpow_two, Real.rpow_two, abs_mul, mul_pow, sq_abs (scale dims)]
    have hint_fluct : Integrable (fun ω ↦ |fluct dims ω| ^ (2 : ℝ)) μ :=
      hfluct_Lp.integrable_sq.congr (ae_of_all _ fun ω ↦ by
        dsimp only; rw [Real.rpow_two, sq_abs])
    refine ⟨hint_fluct, ?_⟩
    have hB_indep : iIndepFun
        (Function.uncurry fun (i : Fin (dims 0)) (j : Fin (dims 1)) ↦ A i.1 j.1) μ :=
      hindep.precomp (g := fun u : Fin (dims 0) × Fin (dims 1) ↦ (u.1.1, u.2.1))
        fun u₁ u₂ h ↦ by
          rcases u₁ with ⟨i₁, j₁⟩; rcases u₂ with ⟨i₂, j₂⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at h ⊢; exact h
    have hB_Lp : ∀ (i : Fin (dims 0)) (j : Fin (dims 1)),
        MemLp (A i.1 j.1) (ENNReal.ofReal (2 * 1)) μ := fun i j ↦ by
      rw [mul_one]; exact (hiid i.1 j.1).symm.memLp_snd hmom_of2
    have hconc := integral_abs_sum_abs_linear_sub_mean_rpow_le (α := 1) le_rfl
      (fun (_ : Fin (dims 0)) (_ : Fin (dims 1)) ↦ (1 : ℝ))
      (fun i j ↦ A i.1 j.1) hB_indep hB_Lp
    simp only [one_mul] at hconc
    have hrhs_eval : ∫ ω, (∑ i : Fin (dims 0), ∑ j : Fin (dims 1),
          (1 : ℝ) ^ 2 * (A i.1 j.1 ω - ∫ ω', A i.1 j.1 ω' ∂μ) ^ 2) ^ (1 : ℝ) ∂μ =
        (dims 0 : ℝ) * (dims 1 : ℝ) := by
      have hmean_ij : ∀ (i : Fin (dims 0)) (j : Fin (dims 1)),
          ∫ ω', A i.1 j.1 ω' ∂μ = 0 := fun i j ↦ (hiid i.1 j.1).integral_eq.trans hmean
      have hvar_ij : ∀ (i : Fin (dims 0)) (j : Fin (dims 1)),
          ∫ ω, (A i.1 j.1 ω) ^ 2 ∂μ = 1 := fun i j ↦ (hiid i.1 j.1).sq.integral_eq.trans hvar
      simp_rw [Real.rpow_one, one_pow, one_mul, hmean_ij, sub_zero]
      rw [integral_finsetSum Finset.univ fun (i : Fin (dims 0)) _ ↦
        integrable_finsetSum Finset.univ fun (j : Fin (dims 1)) _ ↦
          ((hiid i.1 j.1).symm.memLp_snd hmom2).integrable_sq]
      simp_rw [fun i : Fin (dims 0) ↦
        integral_finsetSum Finset.univ fun (j : Fin (dims 1)) _ ↦
          ((hiid i.1 j.1).symm.memLp_snd hmom2).integrable_sq, hvar_ij]
      simp
    have hconc' : ∫ ω, |X dims ω - ∫ ω', X dims ω' ∂μ| ^ (2 * (1 : ℝ)) ∂μ ≤
        84 * ((dims 0 : ℝ) * (dims 1 : ℝ)) := by
      rw [hrhs_eval, Real.rpow_one] at hconc
      exact hconc.trans_eq (by ring)
    rw [hsq_eq, integral_const_mul]
    have hscale_sq : (scale dims) ^ 2 * ((dims 0 : ℝ) * (dims 1 : ℝ)) =
        (dims 1 : ℝ) ^ (-1 : ℝ) := by
      dsimp only [scale]
      have hn0_sq : ((dims 0 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (dims 0 : ℝ) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0_pos.le]
        norm_num [Real.rpow_neg_one, inv_mul_cancel₀ hn0_pos.ne']
      rw [mul_pow, Real.rpow_neg_one]
      calc ((dims 1 : ℝ)⁻¹ ^ 2 * ((dims 0 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) *
            ((dims 0 : ℝ) * (dims 1 : ℝ))
          = (((dims 0 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (dims 0 : ℝ)) *
              ((dims 1 : ℝ)⁻¹ * ((dims 1 : ℝ)⁻¹ * (dims 1 : ℝ))) := by ring
        _ = (dims 1 : ℝ)⁻¹ := by rw [hn0_sq, one_mul, inv_mul_cancel₀ hn1_pos.ne', mul_one]
    calc (scale dims) ^ 2 * ∫ ω, |X dims ω - ∫ ω', X dims ω' ∂μ| ^ (2 * (1 : ℝ)) ∂μ
        ≤ (scale dims) ^ 2 * (84 * ((dims 0 : ℝ) * (dims 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hconc' (sq_nonneg _)
      _ = 84 * ((scale dims) ^ 2 * ((dims 0 : ℝ) * (dims 1 : ℝ))) := by ring
      _ = 84 * (dims 1 : ℝ) ^ (-1 : ℝ) := by rw [hscale_sq]
  have hcol0_indep : iIndepFun (fun i : ℕ ↦ A i 0) μ :=
    hindep.precomp (g := fun i : ℕ ↦ (i, 0)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hdet_tendsto : Tendsto detTerm atTop (𝓝 (√(2 / Real.pi))) :=
    (tendsto_inv_sqrt_integral_abs_sum_range hcol0_indep (fun i ↦ hiid i 0) hmean hvar).comp
      (tendsto_eval_atTop 0)
  have hdet_prob := tendstoInProbBalanced_of_tendsto_deterministic μ hdet_tendsto
  have hsum_prob : TendstoInProbBalanced μ (fun dims ω ↦ fluct dims ω + detTerm dims)
      (fun _ ↦ √(2 / Real.pi)) := by
    simpa only [zero_add] using hfluct_zero.add hdet_prob
  refine hsum_prob.congr_of_le (N₀ := 1) fun dims hdims ↦ ?_
  ext ω
  have hn1_ne : (dims 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdims 1; omega)
  have hnorm_eq : ‖ones (m dims) (dims 0) * submatrixFin (fun i j ↦ A i j ω) (dims 0) (dims 1)‖ =
      X dims ω := by
    rw [linfty_opNorm_ones_mul (hm dims)]
    simp [submatrixFin_apply, X]
  have hEX : ∫ ω', X dims ω' ∂μ =
      (dims 1 : ℝ) * ∫ ω', |∑ i ∈ Finset.range (dims 0), A i 0 ω'| ∂μ := by
    dsimp only [X]
    rw [integral_finsetSum Finset.univ fun (j : Fin (dims 1)) _ ↦
      ((memLp_finsetSum Finset.univ fun (i : Fin (dims 0)) _ ↦
        (hiid i.1 j.1).symm.memLp_snd hmom2).integrable one_le_two).norm.congr
        (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)]
    have hcol_eq : ∀ j : Fin (dims 1),
        ∫ ω', |∑ i : Fin (dims 0), A i.1 j.1 ω'| ∂μ =
          ∫ ω', |∑ i ∈ Finset.range (dims 0), A i 0 ω'| ∂μ := fun j ↦ by
      have h1 := integral_abs_weighted_col_eq_col0 (fun _ : Fin (dims 0) ↦ (1 : ℝ))
        hindep hiid j.1
      simp only [one_mul] at h1
      rw [h1]
      exact integral_congr_ae (ae_of_all _ fun ω' ↦
        congrArg abs (Fin.sum_univ_eq_sum_range (fun i ↦ A i 0 ω') (dims 0)))
    simp [hcol_eq]
  rw [hnorm_eq]
  dsimp only [fluct, detTerm, scale]
  rw [hEX]
  field_simp [hn1_ne]
  ring

/-- Fixed-`m` specialization of `tendstoInProbBalanced_ones_mul_single_opNorm` (`1 ≤ m`). -/
theorem tendstoInProbBalanced_ones_mul_single_opNorm_const
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → ℕ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hindep : iIndepFun (Function.uncurry A) μ)
    (hiid : ∀ i j, IdentDistrib (A i j) (A 0 0) μ μ)
    (hmean : ∫ ω, A 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (A 0 0 ω) ^ 2 ∂μ = 1) :
    TendstoInProbBalanced μ
      (fun (dims : Fin 2 → ℕ) ω ↦
        (dims 1 : ℝ)⁻¹ * (dims 0 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ‖ones m (dims 0) * submatrixFin (fun i j ↦ A i j ω) (dims 0) (dims 1)‖)
      (fun _ ↦ √(2 / Real.pi)) :=
  tendstoInProbBalanced_ones_mul_single_opNorm (fun _ ↦ hm) hindep hiid hmean hvar

end SingleMatrixLeftOnes

/-! ### 3. General Random Matrix Products Preceded by an All-Ones Matrix -/

section MultiMatrixLeftOnes

/-- **Products Starting with All-Ones, Varying Outer Row Dimension**:
for `p ≥ 1`, `α > 1`, independent families `A` of i.i.d. centered unit-variance random variables
with finite moment of order `2 * α`, and any positive row-dimension function
`m : (Fin (p + 1) → ℕ) → ℕ` (`1 ≤ m dims`),
`n_p⁻¹ * (n₀ ⋯ n_{p-1}) ^ (-1 / 2) * ‖ones (m dims) n₀ * randomMatrixProd A dims ω‖` converges in
probability to `√(2 / π)` along balanced dimension regimes. -/
theorem tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm_fun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ}
    {m : (Fin (p + 1) → ℕ) → ℕ} (hm : ∀ dims, 1 ≤ m dims)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInProbBalanced μ
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (dims ⟨p, Nat.lt_succ_self p⟩ : ℝ)⁻¹ *
          (∏ r : Fin p, (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖ones (m dims) (dims ⟨0, Nat.zero_lt_succ p⟩) * randomMatrixProd A dims ω‖)
      (fun _ ↦ √(2 / Real.pi)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  cases k with
  | zero =>
    have hind0 : iIndepFun (Function.uncurry (A 0)) μ :=
      hindep.precomp (g := fun u : ℕ × ℕ ↦ (0, u.1, u.2)) fun u₁ u₂ h ↦ by
        rcases u₁ with ⟨i₁, j₁⟩; rcases u₂ with ⟨i₂, j₂⟩
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
    have h1 := tendstoInProbBalanced_ones_mul_single_opNorm hm hind0 (hiid 0) (hmean 0) (hvar 0)
    refine h1.congr_of_le (N₀ := 0) fun dims _ ↦ ?_
    ext ω
    have hsub : submatrixFin (fun i j ↦ A 0 i j ω) (dims 0) (dims 1) =
        Matrix.of fun i j ↦ A 0 i.1 j.1 ω := by
      ext i j; simp
    rw [Fin.prod_univ_one, randomMatrixProd_one]
    simp [hsub]
  | succ k =>
    let p' : ℕ := k + 1
    have hp' : 1 ≤ p' := Nat.succ_pos k
    let β : ℝ := min α (3 / 2)
    have hβ₁ : 1 < β := lt_min hα (by norm_num)
    have hβ_32 : β ≤ 3 / 2 := min_le_right α (3 / 2)
    have hβ₂ : β ≤ 2 := by linarith
    have hβ_pos : 0 < β := by linarith
    have hγ_pos : 0 < β - 1 := sub_pos.mpr hβ₁
    have hmom_β : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * β)) μ := fun r ↦
      (hmom r).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith [min_le_left α (3 / 2)]))
    have hmom_2 : ∀ r, MemLp (A r 0 0) 2 μ := fun r ↦
      (memLp_two_of_integral_sq_eq_one (hiid r 0 0).aemeasurable_fst (hvar r)).1
    have hmom_of2 : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * 1)) μ := fun r ↦ by
      rw [mul_one]
      exact (memLp_two_of_integral_sq_eq_one (hiid r 0 0).aemeasurable_fst (hvar r)).2
    have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ :=
      fun r a b ↦ (hiid r a b).aemeasurable_fst
    obtain ⟨C_col1, _, hC_col1⟩ :=
      exists_const_colSum_rpow_randomMatrixProd hp' (α := 1) le_rfl
    obtain ⟨C_colβ, _, hC_colβ⟩ :=
      exists_const_colSum_rpow_randomMatrixProd hp' hβ₁.le
    obtain ⟨C_sq, _, hC_sq⟩ :=
      exists_const_colSum_sq_concentration_randomMatrixProd hp' hβ₁.le hβ₂
    let A' := prefixArray A
    let r_last : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
    have hindep' := iIndepFun_init_of_succ hindep
    let prodMβ : ℝ := ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * β) ∂μ
    let M_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (2 * β) ∂μ
    have hM_last_nn : 0 ≤ M_last :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    let d_prod' : (Fin (p' + 2) → ℕ) → ℝ := fun dims ↦
      ∏ s : Fin (p' + 1), (prefixDims dims s : ℝ)
    let colSumM : {m₀ d : ℕ} → Matrix (Fin m₀) (Fin d) ℝ → Fin d → ℝ :=
      fun {_ _} M j ↦ ∑ i, M i j
    let S_mat : {m₀ d : ℕ} → Matrix (Fin m₀) (Fin d) ℝ → ℝ :=
      fun {_ _} M ↦ ∑ j, (colSumM M j) ^ 2
    let R_mat : {m₀ d : ℕ} → Matrix (Fin m₀) (Fin d) ℝ → ℝ :=
      fun {_ _} M ↦ ∑ j, |colSumM M j| ^ (2 * β)
    let X_mat : {m₀ d n_last : ℕ} → Matrix (Fin m₀) (Fin d) ℝ →
        Matrix (Fin d) (Fin n_last) ℝ → ℝ :=
      fun {_ d n_last} M b ↦ ∑ l : Fin n_last, |∑ j : Fin d, colSumM M j * b j l|
    let E₁_mat : {m₀ d : ℕ} → Matrix (Fin m₀) (Fin d) ℝ → ℝ :=
      fun {_ d} M ↦ ∫ ω₂, |∑ j : Fin d, colSumM M j * A r_last j.1 0 ω₂| ∂μ
    let E_mat : (dims : Fin (p' + 2) → ℕ) →
        Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩))
          (Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩)) ℝ → ℝ :=
      fun dims M ↦ ∫ ω₂, X_mat M (lastSliceMat A dims ω₂) ∂μ
    have hE₁_meas : ∀ (m₀ d : ℕ), Measurable (@E₁_mat m₀ d) := fun m₀ d ↦ by
      let col0 : Ω → Fin d → ℝ := fun ω j ↦ A r_last j.1 0 ω
      have hcol0_ae : AEMeasurable col0 μ :=
        aemeasurable_pi_iff.mpr fun j ↦ hA_ae r_last j.1 0
      let g : Matrix (Fin m₀) (Fin d) ℝ × (Fin d → ℝ) → ℝ :=
        fun z ↦ |∑ j : Fin d, colSumM z.1 j * z.2 j|
      have hg_meas : Measurable g :=
        continuous_abs.measurable.comp
          (Finset.measurable_sum Finset.univ fun j _ ↦
            (Finset.measurable_sum Finset.univ fun _ _ ↦
              measurable_fst.eval_matrix).mul (measurable_pi_apply j |>.comp measurable_snd))
      have heq : (@E₁_mat m₀ d) = fun M ↦ ∫ v, g (M, v) ∂(μ.map col0) := by
        ext M
        exact (integral_map (f := fun v ↦ g (M, v)) hcol0_ae
          (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
      rw [heq]
      exact hg_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hE_eq_mul_E₁ : ∀ (dims : Fin (p' + 2) → ℕ) M,
        E_mat dims M = (dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩ : ℝ) * E₁_mat M :=
      fun dims M ↦ by
        dsimp only [E_mat, X_mat]
        simp_rw [Matrix.of_apply]
        rw [integral_finsetSum Finset.univ fun l _ ↦
          ((memLp_finsetSum Finset.univ fun j _ ↦
            (hmom_2 r_last |> (hiid r_last j.1 l.1).symm.memLp_snd).const_mul
              (colSumM M j)).integrable one_le_two).norm.congr
                (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)]
        have hind_last : iIndepFun (Function.uncurry (A r_last)) μ :=
          hindep.precomp (g := fun u : ℕ × ℕ ↦ (r_last, u.1, u.2)) fun u₁ u₂ h ↦ by
            rcases u₁ with ⟨i₁, j₁⟩; rcases u₂ with ⟨i₂, j₂⟩
            simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
        have hcol_eq : ∀ l : Fin (dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩),
            ∫ ω₂, |∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
              colSumM M j * A r_last j.1 l.1 ω₂| ∂μ = E₁_mat M :=
          fun l ↦ integral_abs_weighted_col_eq_col0 (colSumM M) hind_last (hiid r_last) l.1
        rw [Finset.sum_congr rfl fun l _ ↦ hcol_eq l]
        simp
    let fluct : (Fin (p' + 2) → ℕ) → Ω → ℝ := fun dims ω ↦
      (dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩ : ℝ)⁻¹ * d_prod' dims ^ (-(1 / 2 : ℝ)) *
        (X_mat (randomMatrixProd A' (prefixDims dims) ω) (lastSliceMat A dims ω) -
          E_mat dims (randomMatrixProd A' (prefixDims dims) ω))
    let gaussErr : (Fin (p' + 2) → ℕ) → Ω → ℝ := fun dims ω ↦
      d_prod' dims ^ (-(1 / 2 : ℝ)) * E₁_mat (randomMatrixProd A' (prefixDims dims) ω) -
        √(2 / Real.pi) * √(S_mat (randomMatrixProd A' (prefixDims dims) ω) / d_prod' dims)
    let sqErr : (Fin (p' + 2) → ℕ) → Ω → ℝ := fun dims ω ↦
      √(2 / Real.pi) *
        (√(S_mat (randomMatrixProd A' (prefixDims dims) ω) / d_prod' dims) - 1)
    -- Piece 1: conditional fluctuation -> 0 in balanced probability
    have hfluct_zero : TendstoInProbBalanced μ fluct (fun _ ↦ 0) := by
      refine tendstoInProbBalanced_zero_of_rpow_bound
        (q₀ := ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩) (r := 2) (γ := 1) two_pos one_pos
        fun _ ↦ ⟨84 * C_col1, 1, fun dims hdims _ ↦ ?_⟩
      let dims' := prefixDims dims
      let m₀ : ℕ := dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩
      let d : ℕ := dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
      let n_last : ℕ := dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
      have hn_last_pos : (0 : ℝ) < n_last :=
        Nat.cast_pos.mpr (hdims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩)
      have hd_prod'_pos : 0 < d_prod' dims :=
        Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (hdims ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
      let P' := randomMatrixProd A' dims'
      let B_mat := lastSliceMat A dims
      have hP'_ae : AEMeasurable P' μ :=
        aemeasurable_randomMatrixProd dims' fun _ a b ↦ hA_ae _ a b
      have hB_ae := aemeasurable_matrix_of (m := d) (n := n_last) (hA_ae r_last)
      have hind_split := indepFun_randomMatrixProd_init_last dims hindep hA_ae
      let F : Matrix (Fin m₀) (Fin d) ℝ → Matrix (Fin d) (Fin n_last) ℝ → ℝ :=
        fun M b ↦ |X_mat M b - E_mat dims M| ^ (2 : ℝ)
      have hF_meas : Measurable (Function.uncurry F) := by
        have hX_meas : Measurable
            (fun z : Matrix (Fin m₀) (Fin d) ℝ × Matrix (Fin d) (Fin n_last) ℝ ↦
              X_mat z.1 z.2) :=
          Finset.measurable_sum Finset.univ fun _ _ ↦
            continuous_abs.measurable.comp
              (Finset.measurable_sum Finset.univ fun _ _ ↦
                (Finset.measurable_sum Finset.univ fun _ _ ↦
                  measurable_fst.eval_matrix).mul measurable_snd.eval_matrix)
        have hEm_meas : Measurable
            (fun z : Matrix (Fin m₀) (Fin d) ℝ × Matrix (Fin d) (Fin n_last) ℝ ↦
              E_mat dims z.1) := by
          simp_rw [hE_eq_mul_E₁ dims]
          exact ((hE₁_meas m₀ d).comp measurable_fst).const_mul _
        exact (measurable_abs_rpow 2).comp (hX_meas.sub hEm_meas)
      let G : Matrix (Fin m₀) (Fin d) ℝ → ℝ := fun M ↦ 84 * (n_last : ℝ) * S_mat M
      have hG_int : Integrable (fun ω ↦ G (P' ω)) μ :=
        (integrable_finsetSum Finset.univ fun j _ ↦
          (memLp_colSum_randomMatrixProd hp' (by norm_num : (1 : ℝ) / 2 ≤ 1) A' dims' hindep'
            (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom_of2 _) j).mono_exponent
              (by rw [mul_one, show ENNReal.ofReal 2 = 2 by norm_num])
            |>.integrable_sq).const_mul _
      have hB_indep := iIndepFun_slice_uncurry (d := d) (m_last := n_last) hindep r_last
      have hcond : ∀ M, Integrable (fun ω ↦ F M (B_mat ω)) μ ∧
          ∫ ω, F M (B_mat ω) ∂μ ≤ G M := fun M ↦ by
        have hXM_Lp : MemLp (fun ω ↦ X_mat M (B_mat ω)) 2 μ :=
          memLp_finsetSum Finset.univ fun l _ ↦
            (memLp_finsetSum Finset.univ fun j _ ↦
              ((hiid r_last j.1 l.1).symm.memLp_snd (hmom_2 r_last)).const_mul
                (colSumM M j)).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
        have hFM_int : Integrable (fun ω ↦ F M (B_mat ω)) μ := by
          have hsub_sq := (hXM_Lp.sub (memLp_const (E_mat dims M))).integrable_sq
          exact hsub_sq.congr
            (ae_of_all _ fun ω ↦ by dsimp only [F, Pi.sub_apply]; rw [Real.rpow_two, sq_abs])
        have hconc := integral_abs_sum_abs_linear_sub_mean_rpow_le (α := 1) le_rfl
          (fun (j : Fin d) (_ : Fin n_last) ↦ colSumM M j)
          (fun j l ↦ A r_last j.1 l.1) hB_indep
          (fun j l ↦ (hiid r_last j.1 l.1).symm.memLp_snd (hmom_of2 r_last))
        have hmean_B : ∀ (j : Fin d) (l : Fin n_last), ∫ ω', A r_last j.1 l.1 ω' ∂μ = 0 :=
          fun j l ↦ (hiid r_last j.1 l.1).integral_eq.trans (hmean r_last)
        have hvar_B : ∀ (j : Fin d) (l : Fin n_last), ∫ ω, (A r_last j.1 l.1 ω) ^ 2 ∂μ = 1 :=
          fun j l ↦ (hiid r_last j.1 l.1).sq.integral_eq.trans (hvar r_last)
        have hrhs : ∫ ω, (∑ j : Fin d, ∑ l : Fin n_last,
              (colSumM M j) ^ 2 * (A r_last j.1 l.1 ω - ∫ ω', A r_last j.1 l.1 ω' ∂μ) ^ 2) ^
                (1 : ℝ) ∂μ = (n_last : ℝ) * S_mat M := by
          simp_rw [Real.rpow_one, hmean_B, sub_zero]
          rw [integral_finsetSum Finset.univ fun (j : Fin d) _ ↦
            integrable_finsetSum Finset.univ fun (l : Fin n_last) _ ↦
              (((hiid r_last j.1 l.1).symm.memLp_snd (hmom_2 r_last)).integrable_sq).const_mul _]
          have hj : ∀ j : Fin d,
              ∫ ω, ∑ l : Fin n_last, (colSumM M j) ^ 2 * (A r_last j.1 l.1 ω) ^ 2 ∂μ =
                (n_last : ℝ) * (colSumM M j) ^ 2 := fun j ↦ by
            rw [integral_finsetSum Finset.univ fun (l : Fin n_last) _ ↦
              (((hiid r_last j.1 l.1).symm.memLp_snd (hmom_2 r_last)).integrable_sq).const_mul _]
            simp [integral_const_mul, hvar_B, n_last]
          rw [Finset.sum_congr rfl fun j _ ↦ hj j, ← Finset.mul_sum]
        have hconc' : ∫ ω, |X_mat M (B_mat ω) - E_mat dims M| ^ (2 : ℝ) ∂μ ≤ G M := by
          rw [hrhs, mul_one, Real.rpow_one, mul_one] at hconc
          exact hconc.trans_eq (by dsimp only [G]; ring)
        exact ⟨hFM_int, hconc'⟩
      obtain ⟨hFG_int, hFG_le⟩ := indepFun_integral_le_of_cond hind_split hP'_ae hB_ae hF_meas
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hG_int
        (fun M ↦ (hcond M).1) (fun M ↦ (hcond M).2)
      let sc : ℝ := (n_last : ℝ)⁻¹ * d_prod' dims ^ (-(1 / 2 : ℝ))
      have hfluct_eq : (fun ω ↦ |fluct dims ω| ^ (2 : ℝ)) =
          fun ω ↦ sc ^ 2 * F (P' ω) (B_mat ω) := by
        ext ω; dsimp only [fluct, F, sc]
        rw [Real.rpow_two, Real.rpow_two, abs_mul, mul_pow, sq_abs]
      refine ⟨hfluct_eq ▸ hFG_int.const_mul (sc ^ 2), ?_⟩
      rw [hfluct_eq, integral_const_mul]
      have hS_bound : ∫ ω, S_mat (P' ω) ∂μ ≤ C_col1 * d_prod' dims := by
        dsimp only [S_mat]
        rw [integral_finsetSum Finset.univ fun j _ ↦
          (memLp_colSum_randomMatrixProd hp' (by norm_num : (1 : ℝ) / 2 ≤ 1) A' dims' hindep'
            (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom_of2 _) j).mono_exponent
              (by rw [mul_one, show ENNReal.ofReal 2 = 2 by norm_num])
            |>.integrable_sq]
        have hj_le : ∀ j : Fin d, ∫ ω, (colSumM (P' ω) j) ^ 2 ∂μ ≤
            C_col1 * ∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ) := fun j ↦ by
          have hc1 : ∫ ω, |colSumM (P' ω) j| ^ (2 * (1 : ℝ)) ∂μ ≤
              C_col1 * (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ (1 : ℝ) *
                ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * (1 : ℝ)) ∂μ :=
            hC_col1 A' dims' (fun s ↦ hdims _) hindep'
              (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom_of2 _) j
          have hprod1 : (∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * (1 : ℝ)) ∂μ) = 1 := by
            refine Finset.prod_eq_one fun r _ ↦ ?_
            have hsq : (fun ω ↦ |A' r 0 0 ω| ^ (2 * (1 : ℝ))) = fun ω ↦ (A' r 0 0 ω) ^ 2 := by
              ext ω; rw [mul_one, Real.rpow_two, sq_abs]
            rw [hsq, hvar _]
          have hlhs_sq : (fun ω ↦ |colSumM (P' ω) j| ^ (2 * (1 : ℝ))) =
              fun ω ↦ (colSumM (P' ω) j) ^ 2 := by
            ext ω; rw [mul_one, Real.rpow_two, sq_abs]
          rwa [hlhs_sq, hprod1, mul_one, Real.rpow_one] at hc1
        have hd_split : d_prod' dims =
            (d : ℝ) * ∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ) := by
          dsimp only [d_prod', dims', d]
          rw [Fin.prod_univ_castSucc, mul_comm]; rfl
        calc ∑ j : Fin d, ∫ ω, (colSumM (P' ω) j) ^ 2 ∂μ
            ≤ (Finset.univ : Finset (Fin d)).card •
                (C_col1 * ∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) :=
              Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ hj_le j
          _ = C_col1 * d_prod' dims := by rw [hd_split]; simp [nsmul_eq_mul]; ring
      have hG_bound : ∫ ω, G (P' ω) ∂μ ≤ 84 * C_col1 * (n_last : ℝ) * d_prod' dims := by
        dsimp only [G]
        rw [integral_const_mul]
        calc 84 * (n_last : ℝ) * ∫ ω, S_mat (P' ω) ∂μ
            ≤ 84 * (n_last : ℝ) * (C_col1 * d_prod' dims) :=
              mul_le_mul_of_nonneg_left hS_bound (by positivity)
          _ = 84 * C_col1 * (n_last : ℝ) * d_prod' dims := by ring
      have hsc_cancel : sc ^ 2 * (84 * C_col1 * (n_last : ℝ) * d_prod' dims) =
          (84 * C_col1) * (n_last : ℝ) ^ (-1 : ℝ) := by
        dsimp only [sc]
        have hd_sq : (d_prod' dims ^ (-(1 / 2 : ℝ))) ^ 2 * d_prod' dims = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_prod'_pos.le]
          norm_num [Real.rpow_neg_one, inv_mul_cancel₀ hd_prod'_pos.ne']
        rw [mul_pow, Real.rpow_neg_one]
        calc ((n_last : ℝ)⁻¹ ^ 2 * (d_prod' dims ^ (-(1 / 2 : ℝ))) ^ 2) *
              (84 * C_col1 * (n_last : ℝ) * d_prod' dims)
            = (84 * C_col1) * ((d_prod' dims ^ (-(1 / 2 : ℝ))) ^ 2 * d_prod' dims) *
                ((n_last : ℝ)⁻¹ * ((n_last : ℝ)⁻¹ * (n_last : ℝ))) := by ring
          _ = (84 * C_col1) * (n_last : ℝ)⁻¹ := by
              rw [hd_sq, mul_one, inv_mul_cancel₀ hn_last_pos.ne', mul_one]
      calc sc ^ 2 * ∫ ω, F (P' ω) (B_mat ω) ∂μ
          ≤ sc ^ 2 * (84 * C_col1 * (n_last : ℝ) * d_prod' dims) :=
            mul_le_mul_of_nonneg_left (hFG_le.trans hG_bound) (sq_nonneg sc)
        _ = (84 * C_col1) * (n_last : ℝ) ^ (-1 : ℝ) := hsc_cancel
    -- Concentration of S_mat / d_prod' around 1
    have hS_div_conc : ∀ ε > 0, Tendsto (fun dims : Fin (p' + 2) → ℕ ↦
        μ.real {ω | ε ≤ |S_mat (randomMatrixProd A' (prefixDims dims) ω) / d_prod' dims - 1|})
        atTop (𝓝 0) := by
      intro ε hε
      have hεβ_pos : 0 < ε ^ β := Real.rpow_pos_of_pos hε β
      have hsum_t : Tendsto
          (fun dims : Fin (p' + 2) → ℕ ↦
            (C_sq * prodMβ / ε ^ β) *
              ∑ r : Fin p',
                (dims ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ r.2)⟩ : ℝ) ^ (1 - β))
          atTop (𝓝 0) := by
        have hterm : ∀ r : Fin p', Tendsto
            (fun dims : Fin (p' + 2) → ℕ ↦
              (dims ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ r.2)⟩ : ℝ) ^ (1 - β))
            atTop (𝓝 0) := fun r ↦ by
          simpa only [show -(β - 1) = 1 - β by ring] using
            tendsto_rpow_neg_eval_atTop (k := p' + 2)
              ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ r.2)⟩ hγ_pos
        simpa only [mul_zero] using
          (tendsto_sum_zero fun r _ ↦ hterm r).const_mul (C_sq * prodMβ / ε ^ β)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_t
      filter_upwards [eventually_forall_ge_atTop (k := p' + 2) 1] with dims hdims
      let dims' := prefixDims dims
      let P' := randomMatrixProd A' dims'
      have hd_pos : 0 < d_prod' dims :=
        Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (hdims ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
      have hS'_Lp : MemLp (fun ω ↦ S_mat (P' ω) - d_prod' dims) (ENNReal.ofReal β) μ := by
        have hsum_Lp : MemLp (fun ω ↦ S_mat (P' ω)) (ENNReal.ofReal β) μ :=
          memLp_finsetSum Finset.univ fun j _ ↦ by
            have hcol := memLp_colSum_randomMatrixProd hp' (by linarith) A' dims' hindep'
              (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom_β _) j
            have hsq := (memLp_rpow_of_memLp_abs two_pos (by linarith) hcol).ae_eq
              (ae_of_all _ fun ω ↦ by
                change |colSumM (P' ω) j| ^ (2 : ℝ) = (colSumM (P' ω) j) ^ 2
                rw [Real.rpow_two, sq_abs])
            rwa [show (2 * β) / 2 = β by ring] at hsq
        exact hsum_Lp.sub (memLp_const _)
      have hint_S' : Integrable (fun ω ↦ |S_mat (P' ω) - d_prod' dims| ^ β) μ :=
        integrable_abs_rpow_of_memLp hβ_pos hS'_Lp
      have hset : {ω : Ω | ε ≤ |S_mat (P' ω) / d_prod' dims - 1|} =
          {ω : Ω | (ε * d_prod' dims) ^ β ≤ |S_mat (P' ω) - d_prod' dims| ^ β} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        have hdiv : S_mat (P' ω) / d_prod' dims - 1 =
            (S_mat (P' ω) - d_prod' dims) / d_prod' dims := by field_simp [hd_pos.ne']
        rw [hdiv, abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos,
          Real.rpow_le_rpow_iff (mul_nonneg hε.le hd_pos.le) (abs_nonneg _) hβ_pos]
      have hmarkov : (ε * d_prod' dims) ^ β *
            μ.real {ω | (ε * d_prod' dims) ^ β ≤ |S_mat (P' ω) - d_prod' dims| ^ β} ≤
          ∫ ω, |S_mat (P' ω) - d_prod' dims| ^ β ∂μ :=
        mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β) hint_S' _
      have hconc := hC_sq A' dims' (fun s ↦ hdims _) hindep' (fun r a b ↦ hiid _ a b)
        (fun r ↦ hmean _) (fun r ↦ hvar _) (fun r ↦ hmom_β _)
      have hed_pos : 0 < (ε * d_prod' dims) ^ β := Real.rpow_pos_of_pos (mul_pos hε hd_pos) β
      rw [hset]
      refine ((le_div_iff₀' hed_pos).mpr (hmarkov.trans hconc)).trans_eq ?_
      rw [Real.mul_rpow hε.le hd_pos.le]
      have hdβ_ne : d_prod' dims ^ β ≠ 0 := (Real.rpow_pos_of_pos hd_pos β).ne'
      set S_dims : ℝ :=
        ∑ r : Fin p', (dims ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ r.2)⟩ : ℝ) ^ (1 - β)
      change (C_sq * d_prod' dims ^ β * S_dims) * prodMβ / (ε ^ β * d_prod' dims ^ β) =
        (C_sq * prodMβ / ε ^ β) * S_dims
      field_simp [hεβ_pos.ne', hdβ_ne]
    -- Piece 2: Gaussian half-normal approximation error -> 0
    have hgauss_zero : TendstoInProbBalanced μ gaussErr (fun _ ↦ 0) := by
      refine tendstoInProbBalanced_of_tendsto_prob_atTop fun ε hε ↦ ?_
      have hbad_prob : Tendsto (fun dims : Fin (p' + 2) → ℕ ↦
          μ.real {ω | S_mat (randomMatrixProd A' (prefixDims dims) ω) < d_prod' dims / 2})
          atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
          (hS_div_conc (1 / 2) (by norm_num))
        filter_upwards [eventually_forall_ge_atTop (k := p' + 2) 1] with dims hdims
        have hd_pos : 0 < d_prod' dims :=
          Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (hdims ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
        refine measureReal_mono fun ω (hω : S_mat _ < d_prod' dims / 2) ↦ ?_
        simp only [Set.mem_ofPred_eq]
        have hdiv : S_mat (randomMatrixProd A' (prefixDims dims) ω) / d_prod' dims < 1 / 2 :=
          (div_lt_iff₀ hd_pos).mpr (by linarith)
        linarith [le_abs_self (1 - S_mat (randomMatrixProd A' (prefixDims dims) ω) / d_prod' dims),
          abs_sub_comm (S_mat (randomMatrixProd A' (prefixDims dims) ω) / d_prod' dims) 1]
      have hmaj_tendsto : Tendsto (fun dims : Fin (p' + 2) → ℕ ↦
          (4 * 2 ^ (β - (1 : ℝ) / 2) * C_colβ * prodMβ * M_last / ε) *
            (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩ : ℝ) ^ (1 - β))
          atTop (𝓝 0) := by
        have ht : Tendsto (fun dims : Fin (p' + 2) → ℕ ↦
            (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩ : ℝ) ^ (1 - β))
            atTop (𝓝 0) := by
          simpa only [show -(β - 1) = 1 - β by ring] using
            tendsto_rpow_neg_eval_atTop (k := p' + 2)
              ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩ hγ_pos
        simpa only [mul_zero] using ht.const_mul _
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (by simpa only [add_zero] using hbad_prob.add hmaj_tendsto)
      filter_upwards [eventually_forall_ge_atTop (k := p' + 2) 1] with dims hdims
      let dims' := prefixDims dims
      let d : ℕ := dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
      have hd_pos : (0 : ℝ) < d :=
        Nat.cast_pos.mpr (hdims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩)
      have hd_prod'_pos : 0 < d_prod' dims :=
        Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (hdims ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
      let P' := randomMatrixProd A' dims'
      let maj : Ω → ℝ := fun ω ↦
        4 * 2 ^ (β - (1 : ℝ) / 2) * d_prod' dims ^ (-β) * R_mat (P' ω) * M_last
      have hsub : {ω : Ω | ε ≤ |gaussErr dims ω - 0|} ⊆
          {ω : Ω | S_mat (P' ω) < d_prod' dims / 2} ∪ {ω : Ω | ε ≤ maj ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_union] at hω ⊢
        by_cases hlt : S_mat (P' ω) < d_prod' dims / 2
        · exact Or.inl hlt
        · right
          push Not at hlt
          have hcol0_indep : iIndepFun (fun j : Fin d ↦ A r_last j.1 0) μ :=
            iIndepFun_slice_col (d := d) hindep r_last 0
          have hstein : S_mat (P' ω) ^ (β - (1 : ℝ) / 2) *
                |E₁_mat (P' ω) - √(2 / Real.pi) * √(S_mat (P' ω))| ≤
              4 * R_mat (P' ω) * M_last := by
            have hs := mul_abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le
              (a := colSumM (P' ω)) hβ₁.le hβ_32 hcol0_indep
              (fun j ↦ (hiid r_last j.1 0).integral_eq.trans (hmean r_last))
              (fun j ↦ (hiid r_last j.1 0).sq.integral_eq.trans (hvar r_last))
              (fun j ↦ (hiid r_last j.1 0).symm.memLp_snd (hmom_β r_last))
            have hmom_j : ∀ j : Fin d, ∫ ω', |A r_last j.1 0 ω'| ^ (2 * β) ∂μ = M_last :=
              fun j ↦ identDistrib_integral_abs_rpow (hiid r_last j.1 0) (2 * β)
            simp_rw [hmom_j, ← Finset.sum_mul, ← mul_assoc] at hs
            exact hs
          have hrpow_ge : (d_prod' dims / 2) ^ (β - (1 : ℝ) / 2) ≤
              S_mat (P' ω) ^ (β - (1 : ℝ) / 2) :=
            Real.rpow_le_rpow (half_pos hd_prod'_pos).le hlt (by linarith)
          have hge_pos : 0 < (d_prod' dims / 2) ^ (β - (1 : ℝ) / 2) :=
            Real.rpow_pos_of_pos (half_pos hd_prod'_pos) _
          have hdiff_le : |E₁_mat (P' ω) - √(2 / Real.pi) * √(S_mat (P' ω))| ≤
              ((d_prod' dims / 2) ^ (β - (1 : ℝ) / 2))⁻¹ *
                (4 * R_mat (P' ω) * M_last) := by
            rw [inv_mul_eq_div, le_div_iff₀' hge_pos]
            exact (mul_le_mul_of_nonneg_right hrpow_ge (abs_nonneg _)).trans hstein
          have hg_eq : |gaussErr dims ω| =
              d_prod' dims ^ (-(1 / 2 : ℝ)) *
                |E₁_mat (P' ω) - √(2 / Real.pi) * √(S_mat (P' ω))| := by
            dsimp only [gaussErr]
            have hsq_div : √(S_mat (P' ω) / d_prod' dims) =
                d_prod' dims ^ (-(1 / 2 : ℝ)) * √(S_mat (P' ω)) := by
              rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), div_eq_mul_inv,
                mul_comm, Real.sqrt_eq_rpow (d_prod' dims), Real.rpow_neg hd_prod'_pos.le]
            rw [hsq_div, show d_prod' dims ^ (-(1 / 2 : ℝ)) * E₁_mat (P' ω) -
                √(2 / Real.pi) * (d_prod' dims ^ (-(1 / 2 : ℝ)) * √(S_mat (P' ω))) =
              d_prod' dims ^ (-(1 / 2 : ℝ)) *
                (E₁_mat (P' ω) - √(2 / Real.pi) * √(S_mat (P' ω))) by ring,
              abs_mul, abs_of_pos (Real.rpow_pos_of_pos hd_prod'_pos _)]
          have halg : d_prod' dims ^ (-(1 / 2 : ℝ)) *
              (((d_prod' dims / 2) ^ (β - (1 : ℝ) / 2))⁻¹ * (4 * R_mat (P' ω) * M_last)) =
              maj ω := by
            dsimp only [maj]
            rw [Real.div_rpow hd_prod'_pos.le zero_le_two, inv_div,
              div_eq_mul_inv (2 ^ (β - (1 : ℝ) / 2)), ← Real.rpow_neg hd_prod'_pos.le]
            have hexp : d_prod' dims ^ (-(1 / 2 : ℝ)) *
                d_prod' dims ^ (-(β - (1 : ℝ) / 2)) = d_prod' dims ^ (-β) := by
              rw [← Real.rpow_add hd_prod'_pos]; congr 1; ring
            calc d_prod' dims ^ (-(1 / 2 : ℝ)) *
                  ((2 ^ (β - (1 : ℝ) / 2) * d_prod' dims ^ (-(β - (1 : ℝ) / 2))) *
                    (4 * R_mat (P' ω) * M_last))
                = 4 * 2 ^ (β - (1 : ℝ) / 2) *
                    (d_prod' dims ^ (-(1 / 2 : ℝ)) * d_prod' dims ^ (-(β - (1 : ℝ) / 2))) *
                    R_mat (P' ω) * M_last := by ring
              _ = 4 * 2 ^ (β - (1 : ℝ) / 2) * d_prod' dims ^ (-β) *
                    R_mat (P' ω) * M_last := by rw [hexp]
          refine hω.trans ?_
          rw [hg_eq]
          exact (mul_le_mul_of_nonneg_left hdiff_le
            (Real.rpow_nonneg hd_prod'_pos.le _)).trans_eq halg
      have hmaj_int : Integrable maj μ := by
        dsimp only [maj, R_mat]
        exact ((integrable_finsetSum Finset.univ fun j _ ↦
          integrable_abs_rpow_of_memLp (by linarith)
            (memLp_colSum_randomMatrixProd hp' (by linarith) A' dims' hindep'
              (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom_β _) j)).const_mul
          _).mul_const M_last
      have hmarkov_maj : ε * μ.real {ω | ε ≤ maj ω} ≤ ∫ ω, maj ω ∂μ :=
        mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun ω ↦ mul_nonneg
            (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) hM_last_nn)
          hmaj_int ε
      have hR_bound : ∫ ω, R_mat (P' ω) ∂μ ≤
          C_colβ * (d : ℝ) *
            (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ β * prodMβ := by
        dsimp only [R_mat]
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_abs_rpow_of_memLp (by linarith)
            (memLp_colSum_randomMatrixProd hp' (by linarith) A' dims' hindep'
              (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom_β _) j)]
        calc ∑ j : Fin d, ∫ ω, |colSumM (P' ω) j| ^ (2 * β) ∂μ
            ≤ (Finset.univ : Finset (Fin d)).card •
                (C_colβ * (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ β *
                  prodMβ) :=
              Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦
                hC_colβ A' dims' (fun s ↦ hdims _) hindep' (fun r a b ↦ hiid _ a b)
                  (fun r ↦ hmean _) (fun r ↦ hmom_β _) j
          _ = C_colβ * (d : ℝ) *
                (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ β * prodMβ := by
              simp [nsmul_eq_mul]; ring
      have hmaj_prob_le : μ.real {ω | ε ≤ maj ω} ≤
          (4 * 2 ^ (β - (1 : ℝ) / 2) * C_colβ * prodMβ * M_last / ε) *
            (d : ℝ) ^ (1 - β) := by
        rw [← le_div_iff₀' hε] at hmarkov_maj
        refine hmarkov_maj.trans ?_
        dsimp only [maj]
        rw [integral_mul_const, integral_const_mul]
        let P_init : ℝ := ∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)
        have hP_pos : 0 < P_init := Finset.prod_pos fun r _ ↦
          Nat.cast_pos.mpr (hdims ⟨r.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt r.2)⟩)
        have hd_split : d_prod' dims = P_init * (d : ℝ) := by
          dsimp only [d_prod', dims', P_init, d]
          rw [Fin.prod_univ_castSucc]; rfl
        have hd_rpow : d_prod' dims ^ (-β) = P_init ^ (-β) * (d : ℝ) ^ (-β) := by
          rw [hd_split, Real.mul_rpow hP_pos.le hd_pos.le]
        have hP_cancel : P_init ^ (-β) * P_init ^ β = 1 := by
          rw [← Real.rpow_add hP_pos, neg_add_cancel, Real.rpow_zero]
        have hd_exp : (d : ℝ) ^ (-β) * (d : ℝ) = (d : ℝ) ^ (1 - β) := by
          rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring
        have hnum_le : 4 * 2 ^ (β - (1 : ℝ) / 2) * d_prod' dims ^ (-β) *
              (∫ ω, R_mat (P' ω) ∂μ) * M_last ≤
            (4 * 2 ^ (β - (1 : ℝ) / 2) * C_colβ * prodMβ * M_last) * (d : ℝ) ^ (1 - β) := by
          calc 4 * 2 ^ (β - (1 : ℝ) / 2) * d_prod' dims ^ (-β) *
                (∫ ω, R_mat (P' ω) ∂μ) * M_last
              ≤ 4 * 2 ^ (β - (1 : ℝ) / 2) * d_prod' dims ^ (-β) *
                  (C_colβ * (d : ℝ) * P_init ^ β * prodMβ) * M_last :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hR_bound (by positivity)) hM_last_nn
            _ = (4 * 2 ^ (β - (1 : ℝ) / 2) * C_colβ * prodMβ * M_last) *
                  (P_init ^ (-β) * P_init ^ β) * ((d : ℝ) ^ (-β) * (d : ℝ)) := by
                rw [hd_rpow]; ring
            _ = (4 * 2 ^ (β - (1 : ℝ) / 2) * C_colβ * prodMβ * M_last) *
                  (d : ℝ) ^ (1 - β) := by rw [hP_cancel, hd_exp, mul_one]
        exact (div_le_div_of_nonneg_right hnum_le hε.le).trans_eq (div_mul_eq_mul_div _ _ _).symm
      calc μ.real {ω | ε ≤ |gaussErr dims ω - 0|}
          ≤ μ.real ({ω | S_mat (P' ω) < d_prod' dims / 2} ∪ {ω | ε ≤ maj ω}) :=
            measureReal_mono hsub
        _ ≤ μ.real {ω | S_mat (P' ω) < d_prod' dims / 2} + μ.real {ω | ε ≤ maj ω} :=
            measureReal_union_le _ _
        _ ≤ μ.real {ω | S_mat (P' ω) < d_prod' dims / 2} +
              (4 * 2 ^ (β - (1 : ℝ) / 2) * C_colβ * prodMβ * M_last / ε) *
                (d : ℝ) ^ (1 - β) :=
            add_le_add le_rfl hmaj_prob_le
    -- Piece 3: √(2 / π) * (√(S / d_prod') - 1) -> 0
    have hsqErr_zero : TendstoInProbBalanced μ sqErr (fun _ ↦ 0) := by
      refine tendstoInProbBalanced_of_tendsto_prob_atTop fun ε hε ↦ ?_
      have hc_pos : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (hS_div_conc (ε / √(2 / Real.pi)) (div_pos hε hc_pos))
      filter_upwards [eventually_forall_ge_atTop (k := p' + 2) 1] with dims hdims
      have hd_pos : 0 < d_prod' dims :=
        Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (hdims ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, sub_zero, sqErr] at hω ⊢
      rw [abs_mul, abs_of_pos hc_pos, ← div_le_iff₀' hc_pos] at hω
      exact hω.trans (abs_sqrt_sub_one_le
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hd_pos.le))
    -- Combine all 3 pieces
    have hsum_prob : TendstoInProbBalanced μ
        (fun dims ω ↦ (fluct dims ω + gaussErr dims ω + sqErr dims ω) + √(2 / Real.pi))
        (fun _ ↦ √(2 / Real.pi)) := by
      have h0 := (hfluct_zero.add hgauss_zero).add hsqErr_zero
      simpa only [add_zero, zero_add] using
        h0.add (TendstoInProbBalanced.const μ (fun _ ↦ √(2 / Real.pi)))
    refine hsum_prob.congr_of_le (N₀ := 1) fun dims hdims ↦ ?_
    ext ω
    have hn_last_ne : (dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := hdims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩; omega)
    have hnorm_eq :
        ‖ones (m dims) (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩) * randomMatrixProd A dims ω‖ =
        X_mat (randomMatrixProd A' (prefixDims dims) ω) (lastSliceMat A dims ω) := by
      rw [linfty_opNorm_ones_mul (hm dims)]
      dsimp only [X_mat, colSumM, A']
      refine Finset.sum_congr rfl fun l _ ↦ congrArg abs ?_
      simp_rw [randomMatrixProd_succ, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    have hprod_eq : (∏ r : Fin (p' + 1), (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) =
        d_prod' dims := rfl
    rw [hnorm_eq, hprod_eq]
    dsimp only [fluct, gaussErr, sqErr]
    rw [hE_eq_mul_E₁ dims]
    dsimp only [p'] at hn_last_ne ⊢
    field_simp [hn_last_ne]
    ring

/-- **Products Starting with All-Ones**:
for `p ≥ 1`, `α > 1`, independent families `A` of i.i.d. centered unit-variance random variables
with finite moment of order `2 * α`, and `1 ≤ m`,
`n_p⁻¹ * (n₀ ⋯ n_{p-1}) ^ (-1 / 2) * ‖ones m n₀ * randomMatrixProd A dims ω‖` converges in
probability to `√(2 / π)` along balanced dimension regimes. -/
theorem tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInProbBalanced μ
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (dims ⟨p, Nat.lt_succ_self p⟩ : ℝ)⁻¹ *
          (∏ r : Fin p, (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖ones m (dims ⟨0, Nat.zero_lt_succ p⟩) * randomMatrixProd A dims ω‖)
      (fun _ ↦ √(2 / Real.pi)) :=
  tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm_fun hp hα (fun _ ↦ hm)
    hindep hiid hmean hvar hmom

end MultiMatrixLeftOnes

/-! ### 4. Intended-Domain Standard Gaussian Witness -/

section GaussianWitness

/-- Intended-domain joint non-vacuity witness for
`tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm`: for every `p ≥ 1`, `α > 1`, and
`m ≥ 1`, the infinite product of standard Gaussian distributions `gaussianReal 0 1` on
`Ω = (Fin p × ℕ × ℕ) → ℝ` carries an array `A : Fin p → ℕ → ℕ → Ω → ℝ` of mutually independent
standard Gaussian entries jointly satisfying all hypotheses of
`tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm`, so the normalized
$\ell^\infty \to \ell^\infty$ operator norm of `ones m n₀ * randomMatrixProd A dims ω` converges
in probability along balanced dimension regimes to `√(2 / π)`. -/
theorem exists_gaussian_leftOnes_randomMatrixProd_witness
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Fin p → ℕ → ℕ → Ω → ℝ),
      (∀ r i j, HasLaw (A r i j) (gaussianReal 0 1) μ) ∧
      iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ ∧
      (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) ∧
      (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) ∧
      (∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1) ∧
      (∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) ∧
      TendstoInProbBalanced μ
        (fun (dims : Fin (p + 1) → ℕ) ω ↦
          (dims ⟨p, Nat.lt_succ_self p⟩ : ℝ)⁻¹ *
            (∏ r : Fin p, (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
            ‖ones m (dims ⟨0, Nat.zero_lt_succ p⟩) * randomMatrixProd A dims ω‖)
        (fun _ ↦ √(2 / Real.pi)) := by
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
      rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num
    exact hsq.trans hval
  have hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ := fun r ↦
    (hlaw r 0 0).memLp (memLp_id_gaussianReal (Real.toNNReal (2 * α)))
  exact ⟨hlaw, hindep, hiid, hmean, hvar, hmom,
    tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm hp hα hm hindep hiid hmean hvar hmom⟩

end GaussianWitness

end Papers.arxiv_2502_06711
