module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhun Park, Insung Kong, Yongchan Choi,
   Chanmoo Park, Yongdai Kim, "Tensor Product Neural Networks for Functional ANOVA Model",
   arXiv:2502.15215 (v5), https://arxiv.org/abs/2502.15215. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2502_15215.Defs
public import Papers.arxiv_2502_15215.DensityPartition

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# One-Dimensional TPNN Universal Approximation (`|S| = 1`)

Formalization of the one-dimensional approximation construction and decomposition from Appendix A.1
(`|S| = 1`), Lemma A.2 (`\label{lemma_decomp}`), and the `|S| = 1` case of Theorem 3.3
(`\label{thm_approx}`) of Park–Kong–Choi–Park–Kim, "Tensor Product Neural Networks for Functional
ANOVA Model" (`arXiv:2502.15215v5`).

## Main declarations

* `Papers.«arxiv-2502.15215».bumpCoeff`, `Papers.«arxiv-2502.15215».bumpApprox1D`:
  the localized bump ensemble $f_{\mathcal{E}, j}(x) = \sum_{k=1}^K \delta_k \ell_{j,k}(x)$ with
  $\delta_k = \mathbb{E}[\ell_{j,k} g_0] / \mathbb{E}[\ell_{j,k}]$.
* `Papers.«arxiv-2502.15215».oneDimErrorConst`,
  `Papers.«arxiv-2502.15215».oneDim_abs_diff_ratio_near`,
  `Papers.«arxiv-2502.15215».oneDim_bump_far_le`,
  `Papers.«arxiv-2502.15215».oneDim_weighted_abs_diff_le`,
  `Papers.«arxiv-2502.15215».oneDim_bump_error_bound`:
  uniform $O(L / K)$ approximation error bound for $f_{\mathcal{E}, j}$ on $[a, b]$.
* `Papers.«arxiv-2502.15215».lemma_decomp`,
  `Papers.«arxiv-2502.15215».exists_tpnn_of_zero_expectation_bumpApprox1D`:
  inductive step (`\label{lemma_decomp}`) and inductive decomposition into 1D TPNN neurons.
* `Papers.«arxiv-2502.15215».bumpDecompMatrix`,
  `Papers.«arxiv-2502.15215».bumpDecompWeights`,
  `Papers.«arxiv-2502.15215».bumpBasis_sub_integral_eq_sum_decompMatrix`,
  `Papers.«arxiv-2502.15215».bumpApprox1D_eq_sum_tpnn_linear`:
  closed-form linear decomposition matrix converting zero-mean bump expansions into 1D TPNNs.
* `Papers.«arxiv-2502.15215».oneDim_tpnn_approx_explicit`,
  `Papers.«arxiv-2502.15215».oneDim_tpnn_approx`,
  `Papers.«arxiv-2502.15215».singleton_tpnn_approx`:
  the one-dimensional universal approximation theorem at rate $O(1 / (K_j + 1))$ under standard
  Lean axioms.

## Source correspondence

* Appendix A.1, Step 1 (`main.tex:1228-1276`): `bumpCoeff`, `bumpApprox1D`,
  `oneDim_abs_diff_ratio_near`, `oneDim_bump_far_le`, `oneDim_bump_error_bound`.
* Appendix A.1, Step 2 and proof of `\label{lemma_decomp}` (`main.tex:1280-1346`, `1388-1409`):
  `lemma_decomp`, `exists_tpnn_of_zero_expectation_bumpApprox1D`, `bumpDecompMatrix`,
  `bumpDecompWeights`, `bumpApprox1D_eq_sum_tpnn_linear`, `oneDim_tpnn_approx`.
* Section 3.3 (`\label{thm_approx}`, `|S| = 1`): `singleton_tpnn_approx`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_15215

section BumpEnsembleError

/-- Normalized expectation coefficient $\delta_k$ of `g` against the `k`-th bump basis function. -/
def bumpCoeff (μ₀ : Measure ℝ) (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (g : ℝ → ℝ) (k : Fin K) : ℝ :=
  (∫ x, bumpBasis χ γ K k x * g x ∂μ₀) / (∫ x, bumpBasis χ γ K k x ∂μ₀)

/-- Unfolding lemma for `bumpCoeff`. -/
lemma bumpCoeff_def (μ₀ : Measure ℝ) (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (g : ℝ → ℝ) :
    bumpCoeff μ₀ χ γ K g = fun k ↦
      (∫ x, bumpBasis χ γ K k x * g x ∂μ₀) / (∫ x, bumpBasis χ γ K k x ∂μ₀) := rfl

/-- Pointwise evaluation of `bumpCoeff`. -/
@[simp, grind =]
lemma bumpCoeff_apply (μ₀ : Measure ℝ) (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (g : ℝ → ℝ) (k : Fin K) :
    bumpCoeff μ₀ χ γ K g k =
      (∫ x, bumpBasis χ γ K k x * g x ∂μ₀) / (∫ x, bumpBasis χ γ K k x ∂μ₀) := rfl

/-- One-dimensional bump approximation $f_{\mathcal{E}}(x) = \sum_{k} \delta_k \ell_k(x)$. -/
def bumpApprox1D (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (δ : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin K, δ k * bumpBasis χ γ K k x

/-- Unfolding lemma for `bumpApprox1D`. -/
lemma bumpApprox1D_def (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (δ : Fin K → ℝ) :
    bumpApprox1D χ γ K δ = fun x ↦ ∑ k : Fin K, δ k * bumpBasis χ γ K k x := rfl

/-- Pointwise evaluation of `bumpApprox1D`. -/
@[simp, grind =]
lemma bumpApprox1D_apply (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (δ : Fin K → ℝ) (x : ℝ) :
    bumpApprox1D χ γ K δ x = ∑ k : Fin K, δ k * bumpBasis χ γ K k x := rfl

private lemma integrable_bumpBasis_mul {μ₀ : Measure ℝ} (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ)
    {g : ℝ → ℝ} (hg : Integrable g μ₀) (k : Fin K) :
    Integrable (fun x ↦ bumpBasis χ γ K k x * g x) μ₀ := by
  refine hg.bdd_mul (c := 1) (measurable_bumpBasis χ γ K k).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_bumpBasis_le_one χ γ K k x

/-- Weighted sum of the bump coefficients equals the expectation of `g`. -/
lemma sum_bumpCoeff_mul_integral_eq {μ₀ : Measure ℝ} (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ}
    (hK : 1 ≤ K) {g : ℝ → ℝ} (hg : Integrable g μ₀)
    (hpos : ∀ k : Fin K, 0 < ∫ x, bumpBasis χ γ K k x ∂μ₀) :
    ∑ k : Fin K, bumpCoeff μ₀ χ γ K g k * (∫ x, bumpBasis χ γ K k x ∂μ₀) =
      ∫ x, g x ∂μ₀ := by
  have hterm : ∀ k : Fin K,
      bumpCoeff μ₀ χ γ K g k * (∫ x, bumpBasis χ γ K k x ∂μ₀) =
        ∫ x, bumpBasis χ γ K k x * g x ∂μ₀ := fun k ↦ by
    rw [bumpCoeff_apply, div_mul_cancel₀ _ (hpos k).ne']
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun k _ ↦ integrable_bumpBasis_mul χ γ K hg k]
  congr 1 with x
  rw [← Finset.sum_mul, sum_bumpBasis_eq_one χ γ hK x, one_mul]

/-- The bump approximation built from `bumpCoeff` preserves the expectation of `g`. -/
lemma integral_bumpApprox1D_bumpCoeff {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} (hK : 1 ≤ K) {g : ℝ → ℝ} (hg : Integrable g μ₀)
    (hpos : ∀ k : Fin K, 0 < ∫ x, bumpBasis χ γ K k x ∂μ₀) :
    ∫ x, bumpApprox1D χ γ K (bumpCoeff μ₀ χ γ K g) x ∂μ₀ = ∫ x, g x ∂μ₀ := by
  simp_rw [bumpApprox1D_apply]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_bumpBasis μ₀ χ γ K k).const_mul _]
  simp_rw [integral_const_mul]
  exact sum_bumpCoeff_mul_integral_eq χ γ hK hg hpos

/-- When `g` integrates to zero, the weighted sum of its `bumpCoeff` values vanishes. -/
lemma sum_bumpCoeff_mul_integral_eq_zero {μ₀ : Measure ℝ} (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ}
    (hK : 1 ≤ K) {g : ℝ → ℝ} (hg : Integrable g μ₀) (hg0 : ∫ x, g x ∂μ₀ = 0)
    (hpos : ∀ k : Fin K, 0 < ∫ x, bumpBasis χ γ K k x ∂μ₀) :
    ∑ k : Fin K, bumpCoeff μ₀ χ γ K g k * (∫ x, bumpBasis χ γ K k x ∂μ₀) = 0 :=
  (sum_bumpCoeff_mul_integral_eq χ γ hK hg hpos).trans hg0

/-- Explicit 1D error constant for the bump approximation on `[a, b]` with density bounds
`pL ≤ ρ ≤ pU`. -/
def oneDimErrorConst (a b pL pU : ℝ) : ℝ :=
  2 / pL + 2 * (b - a) * pU / ecLowerConst pL pU + (b - a) * pU

/-- Unfolding lemma for `oneDimErrorConst`. -/
lemma oneDimErrorConst_def (a b pL pU : ℝ) :
    oneDimErrorConst a b pL pU =
      2 / pL + 2 * (b - a) * pU / ecLowerConst pL pU + (b - a) * pU := rfl

/-- Positivity of `oneDimErrorConst a b pL pU` for `a < b` and `0 < pL ≤ pU`. -/
lemma oneDimErrorConst_pos {a b pL pU : ℝ} (hab : a < b) (hpL : 0 < pL) (hpLU : pL ≤ pU) :
    0 < oneDimErrorConst a b pL pU := by
  have hpU : 0 < pU := hpL.trans_le hpLU
  have hc0 : 0 < ecLowerConst pL pU := ecLowerConst_pos hpL hpU
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [oneDimErrorConst_def]
  positivity

private lemma monotoneOn_quantilePartition_of_withDensity {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] {a b : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    {K : ℕ} (hK : 1 ≤ K) :
    MonotoneOn (quantilePartition μ₀ a b K) (Set.Iic K) := by
  have hns : NullSingletonClass μ₀ := nullSingletonClass_withDensity_Icc hμ
  exact (strictMonoOn_quantilePartition (measure_compl_Icc_eq_zero hμ) hK).monotoneOn

private lemma mem_Icc_of_mem_partitionCell {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    {K : ℕ} (hK : 1 ≤ K) {r : Fin K} {x : ℝ}
    (hx : x ∈ partitionCell (quantilePartition μ₀ a b K) K r) :
    x ∈ Set.Icc a b := by
  have hsub := partitionCell_subset_Icc (monotoneOn_quantilePartition_of_withDensity hμ hK) r hx
  simpa [quantilePartition_zero, quantilePartition_last μ₀ a b hK] using hsub

private lemma abs_sub_le_of_mem_Icc {a b x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |x - y| ≤ b - a := by
  rw [abs_le]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma integrable_bumpBasis_mul_abs_sub {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (k : Fin K) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    Integrable (fun y ↦ bumpBasis χ γ K k y * |x - y|) μ₀ := by
  have hc : Continuous fun y : ℝ ↦ bumpBasis χ γ K k y * |x - y| :=
    (continuous_bumpBasis χ γ K k).mul (continuous_abs.comp (continuous_const.sub continuous_id))
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable (b - a) ?_
  filter_upwards [ae_mem_Icc_of_withDensity_Icc hμ] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  calc
    |bumpBasis χ γ K k y| * |x - y| ≤ 1 * (b - a) :=
      mul_le_mul (abs_bumpBasis_le_one χ γ K k y) (abs_sub_le_of_mem_Icc hx hy)
        (abs_nonneg _) zero_le_one
    _ = b - a := one_mul _

/-- Global diameter bound `0 ≤ ratio ≤ b - a` on the normalized distance integrals. -/
lemma oneDim_abs_diff_ratio_le_sub {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 1 ≤ K)
    {x : ℝ} (hx : x ∈ Set.Icc a b) (k : Fin K) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    0 ≤ (∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀) ∧
    (∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀) ≤ b - a := by
  intro χ γ
  have hχ : MonotoneOn χ (Set.Iic K) := monotoneOn_quantilePartition_of_withDensity hμ hK
  have hγ : 0 < γ := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hK)) 3
  have hden : 0 < ∫ y, bumpBasis χ γ K k y ∂μ₀ :=
    integral_bumpBasis_pos hμ hab hpL hρm hρb hK k
  have hnn : 0 ≤ ∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀ :=
    integral_nonneg fun y ↦ mul_nonneg (bumpBasis_nonneg hγ hχ k y) (abs_nonneg _)
  have hint_l := integrable_bumpBasis_mul_abs_sub hμ χ γ K k hx
  have hint_r : Integrable (fun y ↦ bumpBasis χ γ K k y * (b - a)) μ₀ :=
    (integrable_bumpBasis μ₀ χ γ K k).mul_const (b - a)
  have hnum : ∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀ ≤
      (b - a) * ∫ y, bumpBasis χ γ K k y ∂μ₀ := by
    calc
      ∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀
        ≤ ∫ y, bumpBasis χ γ K k y * (b - a) ∂μ₀ := by
          refine integral_mono_ae hint_l hint_r ?_
          filter_upwards [ae_mem_Icc_of_withDensity_Icc hμ] with y hy
          exact mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_Icc hx hy)
            (bumpBasis_nonneg hγ hχ k y)
      _ = (b - a) * ∫ y, bumpBasis χ γ K k y ∂μ₀ := by
          rw [integral_mul_const, mul_comm]
  exact ⟨div_nonneg hnn hden.le, (div_le_iff₀ hden).mpr hnum⟩

private lemma abs_sub_near_cell_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 1 ≤ K)
    {r k : Fin K} (hkr : |(k : ℤ) - (r : ℤ)| ≤ 1)
    {x y : ℝ} (hx : x ∈ partitionCell (quantilePartition μ₀ a b K) K r)
    (hy : y ∈ partitionCell (quantilePartition μ₀ a b K) K k) :
    |x - y| ≤ 2 / (pL * (K : ℝ)) := by
  let χ := quantilePartition μ₀ a b K
  have hχ : MonotoneOn χ (Set.Iic K) := monotoneOn_quantilePartition_of_withDensity hμ hK
  have hx' := partitionCell_subset_Icc_step χ K r hx
  have hy' := partitionCell_subset_Icc_step χ K k hy
  have hstep : ∀ i : Fin K, χ ((i : ℕ) + 1) - χ i ≤ 1 / (pL * (K : ℝ)) := fun i ↦
    (quantilePartition_step_bounds hμ hab hpL hρm hρb hK i.isLt).2
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨hkr_lo, hkr_hi⟩ := abs_le.mp hkr
  have hcase : ((k : ℕ) = r) ∨ ((k : ℕ) = (r : ℕ) + 1) ∨ ((r : ℕ) = (k : ℕ) + 1) := by
    omega
  rcases hcase with hkr0 | hkr1 | hkr2
  · have hy'' : y ∈ Set.Icc (χ r) (χ ((r : ℕ) + 1)) := by simpa [hkr0] using hy'
    have hxy : |x - y| ≤ χ ((r : ℕ) + 1) - χ r := by
      rw [abs_le]; exact ⟨by linarith [hx'.1, hy''.2], by linarith [hx'.2, hy''.1]⟩
    calc
      |x - y| ≤ χ ((r : ℕ) + 1) - χ r := hxy
      _ ≤ 1 / (pL * (K : ℝ)) := hstep r
      _ ≤ 2 / (pL * (K : ℝ)) :=
        div_le_div_of_nonneg_right (by norm_num) (mul_pos hpL hKpos).le
  · have hmono0 : χ r ≤ χ ((r : ℕ) + 1) :=
      hχ r.isLt.le (Nat.succ_le_of_lt r.isLt) (Nat.le_succ _)
    have hr2 : (r : ℕ) + 2 ≤ K := by
      have hk := k.isLt
      omega
    have hmono1 : χ ((r : ℕ) + 1) ≤ χ ((r : ℕ) + 2) :=
      hχ (Nat.succ_le_of_lt r.isLt) hr2 (Nat.le_succ _)
    have hy'' : y ∈ Set.Icc (χ ((r : ℕ) + 1)) (χ ((r : ℕ) + 2)) := by
      simpa [hkr1, Nat.add_assoc] using hy'
    have hxy : |x - y| ≤ χ ((r : ℕ) + 2) - χ r := by
      rw [abs_le]
      exact ⟨by linarith [hx'.1, hy''.2], by linarith [hx'.2, hy''.1, hmono0, hmono1]⟩
    have hstep1 := hstep r
    have hstep2 : χ ((r : ℕ) + 2) - χ ((r : ℕ) + 1) ≤ 1 / (pL * (K : ℝ)) := by
      simpa [hkr1, Nat.add_assoc] using hstep k
    calc
      |x - y| ≤ (χ ((r : ℕ) + 2) - χ ((r : ℕ) + 1)) + (χ ((r : ℕ) + 1) - χ r) := by
        linarith
      _ ≤ 1 / (pL * (K : ℝ)) + 1 / (pL * (K : ℝ)) := add_le_add hstep2 hstep1
      _ = 2 / (pL * (K : ℝ)) := by ring
  · have hmono0 : χ k ≤ χ ((k : ℕ) + 1) :=
      hχ k.isLt.le (Nat.succ_le_of_lt k.isLt) (Nat.le_succ _)
    have hk2 : (k : ℕ) + 2 ≤ K := by
      have hr := r.isLt
      omega
    have hmono1 : χ ((k : ℕ) + 1) ≤ χ ((k : ℕ) + 2) :=
      hχ (Nat.succ_le_of_lt k.isLt) hk2 (Nat.le_succ _)
    have hx'' : x ∈ Set.Icc (χ ((k : ℕ) + 1)) (χ ((k : ℕ) + 2)) := by
      simpa [hkr2, Nat.add_assoc] using hx'
    have hxy : |x - y| ≤ χ ((k : ℕ) + 2) - χ k := by
      rw [abs_le]
      exact ⟨by linarith [hx''.1, hy'.2, hmono0, hmono1], by linarith [hx''.2, hy'.1]⟩
    have hstep1 := hstep k
    have hstep2 : χ ((k : ℕ) + 2) - χ ((k : ℕ) + 1) ≤ 1 / (pL * (K : ℝ)) := by
      simpa [hkr2, Nat.add_assoc] using hstep r
    calc
      |x - y| ≤ (χ ((k : ℕ) + 2) - χ ((k : ℕ) + 1)) + (χ ((k : ℕ) + 1) - χ k) := by
        linarith
      _ ≤ 1 / (pL * (K : ℝ)) + 1 / (pL * (K : ℝ)) := add_le_add hstep2 hstep1
      _ = 2 / (pL * (K : ℝ)) := by ring

/-- Near-cell bound (`|(k : ℤ) - (r : ℤ)| ≤ 1`) on the normalized distance integral. -/
lemma oneDim_abs_diff_ratio_near {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 2 ≤ K)
    {x : ℝ} {r k : Fin K}
    (hx : x ∈ partitionCell (quantilePartition μ₀ a b K) K r)
    (hkr : |(k : ℤ) - (r : ℤ)| ≤ 1) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    (∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀) ≤
      (2 / pL + 2 * (b - a) * pU / ecLowerConst pL pU) / (K : ℝ) := by
  intro χ γ
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hχ : MonotoneOn χ (Set.Iic K) := monotoneOn_quantilePartition_of_withDensity hμ hK1
  have hγ : 0 < γ := pow_pos (inv_pos.mpr hKpos) 3
  have hpU : 0 < pU :=
    hpL.trans_le ((hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hx_Icc : x ∈ Set.Icc a b := mem_Icc_of_mem_partitionCell hμ hK1 hx
  have hint_f := integrable_bumpBasis_mul_abs_sub hμ χ γ K k hx_Icc
  have hint_bb := integrable_bumpBasis μ₀ χ γ K k
  have hcell : MeasurableSet (partitionCell χ K k) := measurableSet_partitionCell χ K k
  have hsplit : ∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀ =
      (∫ y in partitionCell χ K k, bumpBasis χ γ K k y * |x - y| ∂μ₀) +
      (∫ y in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k y * |x - y| ∂μ₀) :=
    (integral_add_compl hcell hint_f).symm
  have hden_lo : ecLowerConst pL pU / (K : ℝ) ≤ ∫ y, bumpBasis χ γ K k y ∂μ₀ :=
    ecLowerConst_div_le_integral_bumpBasis hμ hab hpL hρm hρb hK1 k
  have hc0 : 0 < ecLowerConst pL pU := ecLowerConst_pos hpL hpU
  have hden_pos : 0 < ∫ y, bumpBasis χ γ K k y ∂μ₀ :=
    (div_pos hc0 hKpos).trans_le hden_lo
  have h_in_int : ∫ y in partitionCell χ K k, bumpBasis χ γ K k y ∂μ₀ ≤
      ∫ y, bumpBasis χ γ K k y ∂μ₀ :=
    setIntegral_le_integral hint_bb (ae_of_all _ fun y ↦ bumpBasis_nonneg hγ hχ k y)
  have h_in : ∫ y in partitionCell χ K k, bumpBasis χ γ K k y * |x - y| ∂μ₀ ≤
      (2 / (pL * (K : ℝ))) * ∫ y, bumpBasis χ γ K k y ∂μ₀ := by
    calc
      ∫ y in partitionCell χ K k, bumpBasis χ γ K k y * |x - y| ∂μ₀
        ≤ ∫ y in partitionCell χ K k, bumpBasis χ γ K k y * (2 / (pL * (K : ℝ))) ∂μ₀ := by
          refine setIntegral_mono_on hint_f.integrableOn
            (hint_bb.mul_const _).integrableOn hcell fun y hy ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (abs_sub_near_cell_le hμ hab hpL hρm hρb hK1 hkr hx hy)
            (bumpBasis_nonneg hγ hχ k y)
      _ = (2 / (pL * (K : ℝ))) * ∫ y in partitionCell χ K k, bumpBasis χ γ K k y ∂μ₀ := by
          rw [integral_mul_const, mul_comm]
      _ ≤ (2 / (pL * (K : ℝ))) * ∫ y, bumpBasis χ γ K k y ∂μ₀ :=
          mul_le_mul_of_nonneg_left h_in_int (by positivity)
  have h_out : ∫ y in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k y * |x - y| ∂μ₀ ≤
      (b - a) * (2 * pU / (K : ℝ) ^ 2) := by
    calc
      ∫ y in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k y * |x - y| ∂μ₀
        ≤ ∫ y in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k y * (b - a) ∂μ₀ := by
          refine setIntegral_mono_ae_restrict hint_f.integrableOn
            (hint_bb.mul_const _).integrableOn ?_
          filter_upwards [ae_restrict_of_ae (ae_mem_Icc_of_withDensity_Icc hμ)] with y hy
          exact mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_Icc hx_Icc hy)
            (bumpBasis_nonneg hγ hχ k y)
      _ = (b - a) * ∫ y in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k y ∂μ₀ := by
          rw [integral_mul_const, mul_comm]
      _ ≤ (b - a) * (2 * pU / (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (lemma_ec_upp_out hμ hab hpL hρm hρb hK1 k) hba
  have h1 : (∫ y in partitionCell χ K k, bumpBasis χ γ K k y * |x - y| ∂μ₀) /
      (∫ y, bumpBasis χ γ K k y ∂μ₀) ≤ (2 / pL) / (K : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    calc
      ∫ y in partitionCell χ K k, bumpBasis χ γ K k y * |x - y| ∂μ₀
        ≤ (2 / (pL * (K : ℝ))) * ∫ y, bumpBasis χ γ K k y ∂μ₀ := h_in
      _ = (2 / pL) / (K : ℝ) * ∫ y, bumpBasis χ γ K k y ∂μ₀ := by ring
  have h2 : (∫ y in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k y * |x - y| ∂μ₀) /
      (∫ y, bumpBasis χ γ K k y ∂μ₀) ≤
        (2 * (b - a) * pU / ecLowerConst pL pU) / (K : ℝ) := by
    have hnum_nn : 0 ≤ (b - a) * (2 * pU / (K : ℝ) ^ 2) := by positivity
    have hdiv := div_le_div_of_nonneg_left hnum_nn (div_pos hc0 hKpos) hden_lo
    have hdiv1 : (∫ y in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k y * |x - y| ∂μ₀) /
        (∫ y, bumpBasis χ γ K k y ∂μ₀) ≤
          ((b - a) * (2 * pU / (K : ℝ) ^ 2)) / (∫ y, bumpBasis χ γ K k y ∂μ₀) :=
      div_le_div_of_nonneg_right h_out hden_pos.le
    calc
      (∫ y in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k y * |x - y| ∂μ₀) /
          (∫ y, bumpBasis χ γ K k y ∂μ₀)
        ≤ ((b - a) * (2 * pU / (K : ℝ) ^ 2)) / (∫ y, bumpBasis χ γ K k y ∂μ₀) := hdiv1
      _ ≤ ((b - a) * (2 * pU / (K : ℝ) ^ 2)) / (ecLowerConst pL pU / (K : ℝ)) := hdiv
      _ = (2 * (b - a) * pU / ecLowerConst pL pU) / (K : ℝ) := by
          have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
          field_simp
  rw [hsplit, add_div, add_div]
  exact add_le_add h1 h2

/-- Far-cell bound (`2 ≤ |(k : ℤ) - (r : ℤ)|`) on `bumpBasis` and the normalized distance
integral. -/
lemma oneDim_bump_far_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 2 ≤ K)
    {x : ℝ} {r k : Fin K}
    (hx : x ∈ partitionCell (quantilePartition μ₀ a b K) K r)
    (hkr : 2 ≤ |(k : ℤ) - (r : ℤ)|) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    bumpBasis χ γ K k x ≤ pU / (K : ℝ) ^ 2 ∧
    (∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀) ≤ b - a := by
  intro χ γ
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hχ : MonotoneOn χ (Set.Iic K) := monotoneOn_quantilePartition_of_withDensity hμ hK1
  have hγ : 0 < γ := pow_pos (inv_pos.mpr hKpos) 3
  have hpU : 0 < pU :=
    hpL.trans_le ((hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2)
  have hx_Icc : x ∈ Set.Icc a b := mem_Icc_of_mem_partitionCell hμ hK1 hx
  have hx_step := partitionCell_subset_Icc_step χ K r hx
  have hexp_bound : Real.exp (-((K : ℝ) ^ 2 / pU)) ≤ pU / (K : ℝ) ^ 2 := by
    have ht : 0 < (K : ℝ) ^ 2 / pU := div_pos (pow_pos hKpos 2) hpU
    have hle : (K : ℝ) ^ 2 / pU ≤ Real.exp ((K : ℝ) ^ 2 / pU) := by
      linarith [Real.add_one_le_exp ((K : ℝ) ^ 2 / pU)]
    have hinv := inv_anti₀ ht hle
    rw [← Real.exp_neg] at hinv
    simpa [one_div, inv_div] using hinv
  have hbb : bumpBasis χ γ K k x ≤ pU / (K : ℝ) ^ 2 := by
    have hcases : (r : ℕ) + 2 ≤ (k : ℕ) ∨ (k : ℕ) + 2 ≤ (r : ℕ) := by
      rcases le_abs.mp hkr with hkr1 | hkr2 <;> omega
    rcases hcases with hrk | hkr'
    · have hk0 : 0 < (k : ℕ) := by omega
      have hr1 : (r : ℕ) + 1 < K := by omega
      have hstep := (quantilePartition_step_bounds hμ hab hpL hρm hρb hK1 hr1).1
      have hmono : χ ((r : ℕ) + 2) ≤ χ k :=
        hχ (Set.mem_Iic.mpr (by omega)) k.isLt.le hrk
      have hdiff : x - χ k ≤ -(1 / (pU * (K : ℝ))) := by
        dsimp [χ] at hstep ⊢
        linarith [hx_step.2]
      have hdiv : (x - χ k) / γ ≤ -((K : ℝ) ^ 2 / pU) := by
        have hd := div_le_div_of_nonneg_right hdiff hγ.le
        have hcalc : -(1 / (pU * (K : ℝ))) / γ = -((K : ℝ) ^ 2 / pU) := by
          dsimp [γ]; have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'; field_simp
        rwa [hcalc] at hd
      calc
        bumpBasis χ γ K k x ≤ Real.sigmoid ((x - χ k) / γ) :=
          bumpBasis_le_sigmoid_of_pos_index χ γ hK hk0 x
        _ ≤ Real.exp ((x - χ k) / γ) := sigmoid_le_exp _
        _ ≤ Real.exp (-((K : ℝ) ^ 2 / pU)) := Real.exp_le_exp.mpr hdiv
        _ ≤ pU / (K : ℝ) ^ 2 := hexp_bound
    · have hk1 : (k : ℕ) + 1 < K := by omega
      have hr1 : (r : ℕ) - 1 < K := by omega
      have hstep := (quantilePartition_step_bounds hμ hab hpL hρm hρb hK1 hr1).1
      have hr_eq : (r : ℕ) - 1 + 1 = (r : ℕ) := by omega
      rw [hr_eq] at hstep
      have hmono : χ ((k : ℕ) + 1) ≤ χ ((r : ℕ) - 1) :=
        hχ (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
      have hdiff : χ ((k : ℕ) + 1) - x ≤ -(1 / (pU * (K : ℝ))) := by
        dsimp [χ] at hstep ⊢
        linarith [hx_step.1]
      have hdiv : -((x - χ ((k : ℕ) + 1)) / γ) ≤ -((K : ℝ) ^ 2 / pU) := by
        have hd := div_le_div_of_nonneg_right hdiff hγ.le
        have hcalc : -(1 / (pU * (K : ℝ))) / γ = -((K : ℝ) ^ 2 / pU) := by
          dsimp [γ]; have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'; field_simp
        rw [hcalc] at hd
        have hneg : (χ ((k : ℕ) + 1) - x) / γ = -((x - χ ((k : ℕ) + 1)) / γ) := by ring
        rwa [hneg] at hd
      calc
        bumpBasis χ γ K k x ≤ 1 - Real.sigmoid ((x - χ ((k : ℕ) + 1)) / γ) :=
          bumpBasis_le_one_sub_sigmoid_of_lt χ γ hK hk1 x
        _ ≤ Real.exp (-((x - χ ((k : ℕ) + 1)) / γ)) := one_sub_sigmoid_le_exp_neg _
        _ ≤ Real.exp (-((K : ℝ) ^ 2 / pU)) := Real.exp_le_exp.mpr hdiv
        _ ≤ pU / (K : ℝ) ^ 2 := hexp_bound
  exact ⟨hbb, (oneDim_abs_diff_ratio_le_sub hμ hab hpL hρm hρb hK1 hx_Icc k).2⟩

/-- Pointwise bound on the weighted sum of normalized distance integrals across all `k : Fin K`. -/
lemma oneDim_weighted_abs_diff_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 2 ≤ K)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    ∑ k : Fin K, bumpBasis χ γ K k x *
      ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀)) ≤
        oneDimErrorConst a b pL pU / (K : ℝ) := by
  intro χ γ
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hχ : MonotoneOn χ (Set.Iic K) := monotoneOn_quantilePartition_of_withDensity hμ hK1
  have hγ : 0 < γ := pow_pos (inv_pos.mpr hKpos) 3
  have hx_mem : x ∈ Set.Icc (χ 0) (χ K) := by
    simpa [χ, quantilePartition_zero, quantilePartition_last μ₀ a b hK1] using hx
  obtain ⟨r, hr⟩ := (mem_partitionCell_iff_exists hK1 hχ x).mp hx_mem
  let near : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ |(k : ℤ) - (r : ℤ)| ≤ 1)
  let far : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ ¬ |(k : ℤ) - (r : ℤ)| ≤ 1)
  have hpart : ∑ k : Fin K, bumpBasis χ γ K k x *
      ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀)) =
      (∑ k ∈ near, bumpBasis χ γ K k x *
        ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀))) +
      (∑ k ∈ far, bumpBasis χ γ K k x *
        ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin K ↦ |(k : ℤ) - (r : ℤ)| ≤ 1)]
  have hpU : 0 < pU :=
    hpL.trans_le ((hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2)
  have hc0 : 0 < ecLowerConst pL pU := ecLowerConst_pos hpL hpU
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hnear_const_nn : 0 ≤ (2 / pL + 2 * (b - a) * pU / ecLowerConst pL pU) / (K : ℝ) := by
    positivity
  have hnear_sum : ∑ k ∈ near, bumpBasis χ γ K k x *
      ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀)) ≤
      (2 / pL + 2 * (b - a) * pU / ecLowerConst pL pU) / (K : ℝ) := by
    calc
      ∑ k ∈ near, bumpBasis χ γ K k x *
          ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀))
        ≤ ∑ k ∈ near, bumpBasis χ γ K k x *
            ((2 / pL + 2 * (b - a) * pU / ecLowerConst pL pU) / (K : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkr := (Finset.mem_filter.mp hk).2
          exact mul_le_mul_of_nonneg_left
            (oneDim_abs_diff_ratio_near hμ hab hpL hρm hρb hK hr hkr)
            (bumpBasis_nonneg hγ hχ k x)
      _ = (∑ k ∈ near, bumpBasis χ γ K k x) *
          ((2 / pL + 2 * (b - a) * pU / ecLowerConst pL pU) / (K : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k : Fin K, bumpBasis χ γ K k x) *
          ((2 / pL + 2 * (b - a) * pU / ecLowerConst pL pU) / (K : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hnear_const_nn
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ ↦ bumpBasis_nonneg hγ hχ k x
      _ = (2 / pL + 2 * (b - a) * pU / ecLowerConst pL pU) / (K : ℝ) := by
          rw [sum_bumpBasis_eq_one χ γ hK1 x, one_mul]
  have hfar_sum : ∑ k ∈ far, bumpBasis χ γ K k x *
      ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀)) ≤
      (b - a) * pU / (K : ℝ) := by
    calc
      ∑ k ∈ far, bumpBasis χ γ K k x *
          ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀))
        ≤ ∑ _k ∈ far, (pU / (K : ℝ) ^ 2) * (b - a) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkr : 2 ≤ |(k : ℤ) - (r : ℤ)| := by
            have := (Finset.mem_filter.mp hk).2
            omega
          have hfar := oneDim_bump_far_le hμ hab hpL hρm hρb hK hr hkr
          have hnn := (oneDim_abs_diff_ratio_le_sub hμ hab hpL hρm hρb hK1 hx k).1
          exact mul_le_mul hfar.1 hfar.2 hnn (by positivity)
      _ = (far.card : ℝ) * ((pU / (K : ℝ) ^ 2) * (b - a)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ((pU / (K : ℝ) ^ 2) * (b - a)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_univ far).trans (by simp)
      _ = (b - a) * pU / (K : ℝ) := by
          have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
          field_simp
  rw [hpart, oneDimErrorConst_def, add_div]
  exact add_le_add hnear_sum hfar_sum

/-- Uniform `O(L / K)` approximation error bound for the 1D bump approximation `bumpApprox1D`
on `[a, b]`. -/
lemma oneDim_bump_error_bound {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU)
    {L : ℝ≥0} {g₀ : ℝ → ℝ} (hLip : LipschitzOnWith L g₀ (Set.Icc a b))
    {K : ℕ} (hK : 2 ≤ K) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    |g₀ x - bumpApprox1D χ γ K (bumpCoeff μ₀ χ γ K g₀) x| ≤
      (L : ℝ) * oneDimErrorConst a b pL pU / (K : ℝ) := by
  intro χ γ
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hχ : MonotoneOn χ (Set.Iic K) := monotoneOn_quantilePartition_of_withDensity hμ hK1
  have hγ : 0 < γ := pow_pos (inv_pos.mpr hKpos) 3
  have hae_Icc : ∀ᵐ y ∂μ₀, y ∈ Set.Icc a b := ae_mem_Icc_of_withDensity_Icc hμ
  have hg_aem : AEStronglyMeasurable g₀ μ₀ := by
    have hrest : μ₀.restrict (Set.Icc a b) = μ₀ :=
      Measure.restrict_eq_self_of_ae_mem hae_Icc
    rw [← hrest]
    exact hLip.continuousOn.aestronglyMeasurable measurableSet_Icc
  have hg_int : Integrable g₀ μ₀ := by
    refine Integrable.of_bound hg_aem (|g₀ a| + (L : ℝ) * (b - a)) ?_
    filter_upwards [hae_Icc] with y hy
    have hd : |g₀ y - g₀ a| ≤ (L : ℝ) * |y - a| := by
      simpa [Real.dist_eq] using hLip.dist_le_mul y hy a ⟨le_rfl, hab.le⟩
    have hya : |y - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
    rw [Real.norm_eq_abs]
    have h1 : |g₀ y| ≤ |g₀ a| + |g₀ y - g₀ a| := by
      simpa [add_comm] using abs_add_le (g₀ y - g₀ a) (g₀ a)
    nlinarith [NNReal.coe_nonneg L]
  have hterm_coeff : ∀ k : Fin K,
      |g₀ x - bumpCoeff μ₀ χ γ K g₀ k| ≤
        (L : ℝ) * ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) /
          (∫ y, bumpBasis χ γ K k y ∂μ₀)) := fun k ↦ by
    have hden_pos : 0 < ∫ y, bumpBasis χ γ K k y ∂μ₀ :=
      integral_bumpBasis_pos hμ hab hpL hρm hρb hK1 k
    have hint_bb := integrable_bumpBasis μ₀ χ γ K k
    have hint_1 : Integrable (fun y ↦ bumpBasis χ γ K k y * g₀ x) μ₀ :=
      hint_bb.mul_const (g₀ x)
    have hint_2 : Integrable (fun y ↦ bumpBasis χ γ K k y * g₀ y) μ₀ :=
      integrable_bumpBasis_mul χ γ K hg_int k
    have hnum_eq : g₀ x * (∫ y, bumpBasis χ γ K k y ∂μ₀) -
        ∫ y, bumpBasis χ γ K k y * g₀ y ∂μ₀ =
        ∫ y, bumpBasis χ γ K k y * (g₀ x - g₀ y) ∂μ₀ := by
      rw [mul_comm (g₀ x), ← integral_mul_const, ← integral_sub hint_1 hint_2]
      congr 1 with y; ring
    have h_abs_eq : |g₀ x - bumpCoeff μ₀ χ γ K g₀ k| =
        |∫ y, bumpBasis χ γ K k y * (g₀ x - g₀ y) ∂μ₀| /
          (∫ y, bumpBasis χ γ K k y ∂μ₀) := by
      have hden_ne : (∫ y, bumpBasis χ γ K k y ∂μ₀) ≠ 0 := hden_pos.ne'
      have hsub_div : g₀ x - bumpCoeff μ₀ χ γ K g₀ k =
          (g₀ x * (∫ y, bumpBasis χ γ K k y ∂μ₀) -
            ∫ y, bumpBasis χ γ K k y * g₀ y ∂μ₀) /
            (∫ y, bumpBasis χ γ K k y ∂μ₀) := by
        rw [bumpCoeff_apply]
        field_simp [hden_ne]
      rw [hsub_div, hnum_eq, abs_div, abs_of_pos hden_pos]
    have h_int_abs : |∫ y, bumpBasis χ γ K k y * (g₀ x - g₀ y) ∂μ₀| ≤
        (L : ℝ) * ∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀ := by
      have hint_diff : Integrable (fun y ↦ bumpBasis χ γ K k y * |g₀ x - g₀ y|) μ₀ := by
        refine (hint_bb.mul_const (|g₀ x| + |g₀ a| + (L : ℝ) * (b - a))).mono'
          ((measurable_bumpBasis χ γ K k).aestronglyMeasurable.mul
            (aestronglyMeasurable_const.sub hg_aem).norm) ?_
        filter_upwards [hae_Icc] with y hy
        have hbb0 := bumpBasis_nonneg hγ hχ k y
        have hd : |g₀ x - g₀ y| ≤ (L : ℝ) * |x - y| := by
          simpa [Real.dist_eq] using hLip.dist_le_mul x hx y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbb0, abs_abs]
        have hxy : |x - y| ≤ b - a := abs_sub_le_of_mem_Icc hx hy
        calc
          bumpBasis χ γ K k y * |g₀ x - g₀ y|
            ≤ bumpBasis χ γ K k y * ((L : ℝ) * (b - a)) :=
              mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hxy L.2)) hbb0
          _ ≤ bumpBasis χ γ K k y * (|g₀ x| + |g₀ a| + (L : ℝ) * (b - a)) := by
              refine mul_le_mul_of_nonneg_left ?_ hbb0
              linarith [abs_nonneg (g₀ x), abs_nonneg (g₀ a)]
      have hint_lip : Integrable (fun y ↦ bumpBasis χ γ K k y * ((L : ℝ) * |x - y|)) μ₀ := by
        simpa [mul_left_comm] using (integrable_bumpBasis_mul_abs_sub hμ χ γ K k hx).const_mul
          (L : ℝ)
      calc
        |∫ y, bumpBasis χ γ K k y * (g₀ x - g₀ y) ∂μ₀|
          ≤ ∫ y, ‖bumpBasis χ γ K k y * (g₀ x - g₀ y)‖ ∂μ₀ := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y ↦ bumpBasis χ γ K k y * (g₀ x - g₀ y))
        _ = ∫ y, bumpBasis χ γ K k y * |g₀ x - g₀ y| ∂μ₀ := by
            congr 1 with y
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpBasis_nonneg hγ hχ k y)]
        _ ≤ ∫ y, bumpBasis χ γ K k y * ((L : ℝ) * |x - y|) ∂μ₀ := by
            refine integral_mono_ae hint_diff hint_lip ?_
            filter_upwards [hae_Icc] with y hy
            have hd : |g₀ x - g₀ y| ≤ (L : ℝ) * |x - y| := by
              simpa [Real.dist_eq] using hLip.dist_le_mul x hx y hy
            exact mul_le_mul_of_nonneg_left hd (bumpBasis_nonneg hγ hχ k y)
        _ = (L : ℝ) * ∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀ := by
            simp_rw [mul_left_comm (bumpBasis χ γ K k _)]
            exact integral_const_mul (L : ℝ) _
    rw [h_abs_eq, mul_div_assoc']
    exact div_le_div_of_nonneg_right h_int_abs hden_pos.le
  have hsum_eq : g₀ x - bumpApprox1D χ γ K (bumpCoeff μ₀ χ γ K g₀) x =
      ∑ k : Fin K, bumpBasis χ γ K k x * (g₀ x - bumpCoeff μ₀ χ γ K g₀ k) := by
    rw [bumpApprox1D_apply]
    calc
      g₀ x - ∑ k : Fin K, bumpCoeff μ₀ χ γ K g₀ k * bumpBasis χ γ K k x
        = (∑ k : Fin K, bumpBasis χ γ K k x) * g₀ x -
            ∑ k : Fin K, bumpCoeff μ₀ χ γ K g₀ k * bumpBasis χ γ K k x := by
          rw [sum_bumpBasis_eq_one χ γ hK1 x, one_mul]
      _ = ∑ k : Fin K, (bumpBasis χ γ K k x * g₀ x -
            bumpBasis χ γ K k x * bumpCoeff μ₀ χ γ K g₀ k) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          congr 1 with k; ring
      _ = ∑ k : Fin K, bumpBasis χ γ K k x * (g₀ x - bumpCoeff μ₀ χ γ K g₀ k) := by
          congr 1 with k; ring
  rw [hsum_eq]
  calc
    |∑ k : Fin K, bumpBasis χ γ K k x * (g₀ x - bumpCoeff μ₀ χ γ K g₀ k)|
      ≤ ∑ k : Fin K, |bumpBasis χ γ K k x * (g₀ x - bumpCoeff μ₀ χ γ K g₀ k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin K, bumpBasis χ γ K k x * |g₀ x - bumpCoeff μ₀ χ γ K g₀ k| := by
        congr 1 with k
        rw [abs_mul, abs_of_nonneg (bumpBasis_nonneg hγ hχ k x)]
    _ ≤ ∑ k : Fin K, bumpBasis χ γ K k x *
          ((L : ℝ) * ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) /
            (∫ y, bumpBasis χ γ K k y ∂μ₀))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hterm_coeff k) (bumpBasis_nonneg hγ hχ k x)
    _ = (L : ℝ) * ∑ k : Fin K, bumpBasis χ γ K k x *
          ((∫ y, bumpBasis χ γ K k y * |x - y| ∂μ₀) / (∫ y, bumpBasis χ γ K k y ∂μ₀)) := by
        rw [Finset.mul_sum]
        congr 1 with k; ring
    _ ≤ (L : ℝ) * (oneDimErrorConst a b pL pU / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (oneDim_weighted_abs_diff_le hμ hab hpL hρm hρb hK hx) L.2
    _ = (L : ℝ) * oneDimErrorConst a b pL pU / (K : ℝ) := by ring

end BumpEnsembleError

section LemmaDecomp

private lemma integrable_sigmoid_shift (μ₀ : Measure ℝ) [IsFiniteMeasure μ₀] (b γ : ℝ) :
    Integrable (fun x ↦ Real.sigmoid ((x - b) / γ)) μ₀ := by
  have hm : Measurable (fun x : ℝ ↦ Real.sigmoid ((x - b) / γ)) :=
    continuous_sigmoid.measurable.comp ((measurable_id.sub_const b).div_const γ)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact Real.sigmoid_le_one _)

private lemma sum_integral_bumpBasis_split {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {T : ℕ} (hT : 1 ≤ T) (χ : ℕ → ℝ) (γ : ℝ) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) + 1 < T),
        ∫ x, bumpBasis χ γ T t x ∂μ₀) +
      ∫ x, bumpBasis χ γ T ⟨T - 1, by omega⟩ x ∂μ₀ = 1 := by
  let tLast : Fin T := ⟨T - 1, by omega⟩
  have hsum_one : ∑ t : Fin T, ∫ x, bumpBasis χ γ T t x ∂μ₀ = 1 := by
    rw [← integral_finsetSum Finset.univ fun t _ ↦ integrable_bumpBasis μ₀ χ γ T t]
    simp_rw [sum_bumpBasis_eq_one χ γ hT]
    simp
  have hfil : Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) + 1 < T) =
      Finset.univ.erase tLast := by
    ext t
    have htLast : (tLast : ℕ) = T - 1 := rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro ht h
      have hval : (t : ℕ) = T - 1 := (congrArg Fin.val h).trans htLast
      omega
    · intro h
      have hval : (t : ℕ) ≠ T - 1 := fun hv ↦ h (Fin.ext (hv.trans htLast.symm))
      omega
  rw [hfil, Finset.sum_erase_add _ _ (Finset.mem_univ tLast)]
  exact hsum_one

private lemma integral_decomp_tail_eq_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {T : ℕ} (hT : 3 ≤ T) (χ : ℕ → ℝ) (γ : ℝ) (ρ : Fin T → ℝ) :
    let tLast : Fin T := ⟨T - 1, by omega⟩
    let tPrev : Fin T := ⟨T - 2, by omega⟩
    let η : ℝ := -(∫ x, bumpBasis χ γ T tLast x ∂μ₀) * (ρ tLast - ρ tPrev)
    let τ : ℝ := (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) + 1 < T),
      ∫ x, bumpBasis χ γ T t x ∂μ₀) * (ρ tLast - ρ tPrev)
    ∫ x, (η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
      τ * Real.sigmoid ((x - χ (T - 1)) / γ)) ∂μ₀ = 0 := by
  intro tLast tPrev η τ
  have hi1 : Integrable (fun x ↦ η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ))) μ₀ :=
    ((integrable_const 1).sub (integrable_sigmoid_shift μ₀ (χ (T - 1)) γ)).const_mul η
  have hi2 : Integrable (fun x ↦ τ * Real.sigmoid ((x - χ (T - 1)) / γ)) μ₀ :=
    (integrable_sigmoid_shift μ₀ (χ (T - 1)) γ).const_mul τ
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_sub (integrable_const 1) (integrable_sigmoid_shift μ₀ (χ (T - 1)) γ),
    integral_const, probReal_univ, one_smul]
  have hl1 : (tLast : ℕ) + 1 = T := by dsimp [tLast]; omega
  have h_bb : ∫ x, bumpBasis χ γ T tLast x ∂μ₀ =
      ∫ x, Real.sigmoid ((x - χ (T - 1)) / γ) ∂μ₀ := by
    congr 1 with x
    exact bumpBasis_last χ γ (by omega : 2 ≤ T) hl1 x
  have hsplit := sum_integral_bumpBasis_split (by omega : 1 ≤ T) χ γ (μ₀ := μ₀)
  change (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) + 1 < T),
      ∫ x, bumpBasis χ γ T t x ∂μ₀) + ∫ x, bumpBasis χ γ T tLast x ∂μ₀ = 1 at hsplit
  set s : ℝ := ∫ x, Real.sigmoid ((x - χ (T - 1)) / γ) ∂μ₀
  have hsum_s : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) + 1 < T),
      ∫ x, bumpBasis χ γ T t x ∂μ₀ = 1 - s := by
    rw [h_bb] at hsplit
    linarith
  have hη : η = -s * (ρ tLast - ρ tPrev) := by dsimp [η]; rw [h_bb]
  have hτ : τ = (1 - s) * (ρ tLast - ρ tPrev) := by dsimp [τ]; rw [hsum_s]
  rw [hη, hτ]
  ring

/-- Inductive decomposition step (`\label{lemma_decomp}`): any zero-mean linear combination of `T`
bump basis functions (`3 ≤ T`) splits into a zero-mean linear combination of `T - 1` bump basis
functions plus a zero-mean affine combination of `1 - σ((x - χ (T - 1)) / γ)` and
`σ((x - χ (T - 1)) / γ)`. -/
lemma lemma_decomp {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {T : ℕ} (hT : 3 ≤ T)
    (χ : ℕ → ℝ) (γ : ℝ) (ρ : Fin T → ℝ)
    (hmean : ∫ x, (∑ t : Fin T, ρ t * bumpBasis χ γ T t x) ∂μ₀ = 0) :
    ∃ (κ : Fin (T - 1) → ℝ) (η τ : ℝ),
      (∀ x : ℝ, ∑ t : Fin T, ρ t * bumpBasis χ γ T t x =
        (∑ t : Fin (T - 1), κ t * bumpBasis χ γ (T - 1) t x) +
          (η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
            τ * Real.sigmoid ((x - χ (T - 1)) / γ))) ∧
      ∫ x, (∑ t : Fin (T - 1), κ t * bumpBasis χ γ (T - 1) t x) ∂μ₀ = 0 ∧
      ∫ x, (η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
        τ * Real.sigmoid ((x - χ (T - 1)) / γ)) ∂μ₀ = 0 := by
  let tLast : Fin T := ⟨T - 1, by omega⟩
  let tPrev : Fin T := ⟨T - 2, by omega⟩
  let η : ℝ := -(∫ x, bumpBasis χ γ T tLast x ∂μ₀) * (ρ tLast - ρ tPrev)
  let τ : ℝ := (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) + 1 < T),
    ∫ x, bumpBasis χ γ T t x ∂μ₀) * (ρ tLast - ρ tPrev)
  let κ : Fin (T - 1) → ℝ := fun t ↦ ρ ⟨t, by omega⟩ - η
  have hsplit_int : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) + 1 < T),
      ∫ x, bumpBasis χ γ T t x ∂μ₀) + ∫ x, bumpBasis χ γ T tLast x ∂μ₀ = 1 :=
    sum_integral_bumpBasis_split (by omega : 1 ≤ T) χ γ (μ₀ := μ₀)
  have hτη : τ - η = ρ tLast - ρ tPrev := by
    have hfact : τ - η = ((∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) + 1 < T),
        ∫ x, bumpBasis χ γ T t x ∂μ₀) + ∫ x, bumpBasis χ γ T tLast x ∂μ₀) *
        (ρ tLast - ρ tPrev) := by
      dsimp [τ, η]
      ring
    rw [hfact, hsplit_int, one_mul]
  have h_deq : ∀ x : ℝ, ∑ t : Fin T, ρ t * bumpBasis χ γ T t x =
      (∑ t : Fin (T - 1), κ t * bumpBasis χ γ (T - 1) t x) +
        (η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
          τ * Real.sigmoid ((x - χ (T - 1)) / γ)) := by
    intro x
    have hT2 : 2 ≤ T := by omega
    have hTm2 : 2 ≤ T - 1 := by omega
    let tLast' : Fin (T - 1) := ⟨T - 2, by omega⟩
    have htLast_val : (tLast : ℕ) = T - 1 := rfl
    have htPrev_val : (tPrev : ℕ) = T - 2 := rfl
    have htLast'_val : (tLast' : ℕ) = T - 2 := rfl
    have hsum_split : ∑ t : Fin (T - 1), κ t * bumpBasis χ γ (T - 1) t x =
        (∑ t ∈ Finset.univ.erase tLast', κ t * bumpBasis χ γ (T - 1) t x) +
          κ tLast' * bumpBasis χ γ (T - 1) tLast' x :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ tLast')).symm
    have h_erase_eq : ∑ t ∈ Finset.univ.erase tLast', κ t * bumpBasis χ γ (T - 1) t x =
        ∑ t ∈ (Finset.univ.erase tLast).erase tPrev,
          (ρ t - η) * bumpBasis χ γ T t x := by
      refine Finset.sum_bij (fun t _ ↦ ⟨t, by omega⟩) ?_ ?_ ?_ ?_
      · intro t ht
        have hne : (t : ℕ) ≠ T - 2 := fun h ↦
          (Finset.mem_erase.mp ht).1 (Fin.ext (h.trans htLast'_val.symm))
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · exact Fin.ne_of_val_ne (by dsimp; omega)
        · exact Fin.ne_of_val_ne (by dsimp; omega)
      · intro t₁ _ t₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro t ht
        have h1 : t ≠ tPrev := (Finset.mem_erase.mp ht).1
        have h2 : t ≠ tLast := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        have hne1 : (t : ℕ) ≠ T - 2 := fun h ↦ h1 (Fin.ext (h.trans htPrev_val.symm))
        have hne2 : (t : ℕ) ≠ T - 1 := fun h ↦ h2 (Fin.ext (h.trans htLast_val.symm))
        refine ⟨⟨t, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
        exact Fin.ne_of_val_ne (by dsimp; omega)
      · intro t ht
        have hne : (t : ℕ) ≠ T - 2 := fun h ↦
          (Finset.mem_erase.mp ht).1 (Fin.ext (h.trans htLast'_val.symm))
        have h1 : (t : ℕ) + 1 < T - 1 := by omega
        have h2 : (t : ℕ) + 1 < T := by omega
        rcases Nat.eq_zero_or_pos (t : ℕ) with ht0 | ht0
        · rw [bumpBasis_zero χ γ hTm2 ht0 x,
            bumpBasis_zero χ γ hT2 (k := (⟨t, by omega⟩ : Fin T)) ht0 x]
        · have ht0' : 0 < ((⟨t, by omega⟩ : Fin T) : ℕ) := ht0
          rw [bumpBasis_mid χ γ ht0 h1 x, bumpBasis_mid χ γ ht0' h2 x]
    have h_last'_bb : bumpBasis χ γ (T - 1) tLast' x =
        bumpBasis χ γ T tPrev x + bumpBasis χ γ T tLast x := by
      have ht'_eq : (tLast' : ℕ) + 1 = T - 1 := by omega
      have hp0 : 0 < (tPrev : ℕ) := by omega
      have hp1 : (tPrev : ℕ) + 1 < T := by omega
      have hl1 : (tLast : ℕ) + 1 = T := by omega
      have hp_add : (tPrev : ℕ) + 1 = T - 1 := by omega
      have hTm : T - 1 - 1 = T - 2 := by omega
      rw [bumpBasis_last χ γ hTm2 ht'_eq x, bumpBasis_mid χ γ hp0 hp1 x,
        bumpBasis_last χ γ hT2 hl1 x, htPrev_val, hp_add, hTm]
      ring
    have h_sig_eq : η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
        τ * Real.sigmoid ((x - χ (T - 1)) / γ) =
        η + (ρ tLast - ρ tPrev) * bumpBasis χ γ T tLast x := by
      have hl1 : (tLast : ℕ) + 1 = T := by omega
      rw [bumpBasis_last χ γ hT2 hl1 x]
      calc
        η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
            τ * Real.sigmoid ((x - χ (T - 1)) / γ)
          = η + (τ - η) * Real.sigmoid ((x - χ (T - 1)) / γ) := by ring
        _ = η + (ρ tLast - ρ tPrev) * Real.sigmoid ((x - χ (T - 1)) / γ) := by rw [hτη]
    have hκ_last' : κ tLast' = ρ tPrev - η := rfl
    have h_rhs : (∑ t : Fin (T - 1), κ t * bumpBasis χ γ (T - 1) t x) +
        (η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
          τ * Real.sigmoid ((x - χ (T - 1)) / γ)) =
        (∑ t : Fin T, (ρ t - η) * bumpBasis χ γ T t x) + η := by
      rw [hsum_split, h_erase_eq, h_last'_bb, hκ_last', h_sig_eq]
      have hT_split : ∑ t : Fin T, (ρ t - η) * bumpBasis χ γ T t x =
          (∑ t ∈ (Finset.univ.erase tLast).erase tPrev, (ρ t - η) * bumpBasis χ γ T t x) +
            (ρ tPrev - η) * bumpBasis χ γ T tPrev x +
            (ρ tLast - η) * bumpBasis χ γ T tLast x := by
        have hp_mem : tPrev ∈ Finset.univ.erase tLast :=
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega), Finset.mem_univ _⟩
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ tLast),
          ← Finset.sum_erase_add _ _ hp_mem]
      rw [hT_split]
      ring
    rw [h_rhs]
    have hsum_sub : ∑ t : Fin T, (ρ t - η) * bumpBasis χ γ T t x =
        (∑ t : Fin T, ρ t * bumpBasis χ γ T t x) -
          η * ∑ t : Fin T, bumpBasis χ γ T t x := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_sub, sum_bumpBasis_eq_one χ γ (by omega : 1 ≤ T) x, mul_one, sub_add_cancel]
  have h_tail : ∫ x, (η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
      τ * Real.sigmoid ((x - χ (T - 1)) / γ)) ∂μ₀ = 0 :=
    integral_decomp_tail_eq_zero hT χ γ ρ
  refine ⟨κ, η, τ, h_deq, ?_, h_tail⟩
  have h_rem : ∀ x : ℝ, ∑ t : Fin (T - 1), κ t * bumpBasis χ γ (T - 1) t x =
      (∑ t : Fin T, ρ t * bumpBasis χ γ T t x) -
        (η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
          τ * Real.sigmoid ((x - χ (T - 1)) / γ)) := fun x ↦ by
    linarith [h_deq x]
  simp_rw [h_rem]
  have hiT : Integrable (fun x ↦ ∑ t : Fin T, ρ t * bumpBasis χ γ T t x) μ₀ :=
    integrable_finsetSum Finset.univ fun t _ ↦ (integrable_bumpBasis μ₀ χ γ T t).const_mul _
  have hi_tail : Integrable (fun x ↦ η * (1 - Real.sigmoid ((x - χ (T - 1)) / γ)) +
      τ * Real.sigmoid ((x - χ (T - 1)) / γ)) μ₀ :=
    (((integrable_const 1).sub (integrable_sigmoid_shift μ₀ (χ (T - 1)) γ)).const_mul η).add
      ((integrable_sigmoid_shift μ₀ (χ (T - 1)) γ).const_mul τ)
  rw [integral_sub hiT hi_tail, hmean, h_tail, sub_zero]

/-- Inductive TPNN decomposition corollary of `lemma_decomp`: every zero-mean bump expansion
of order `K ≥ 2` equals a linear combination of `K - 1` 1D TPNN neurons. -/
lemma exists_tpnn_of_zero_expectation_bumpApprox1D {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (χ : ℕ → ℝ) (γ : ℝ) :
    ∀ {K : ℕ}, 2 ≤ K → ∀ (ρ : Fin K → ℝ),
      ∫ x, bumpApprox1D χ γ K ρ x ∂μ₀ = 0 →
      ∃ β : Fin (K - 1) → ℝ, ∀ x : ℝ,
        bumpApprox1D χ γ K ρ x =
          ∑ k : Fin (K - 1), β k * tpnnBasis1D μ₀ (χ ((k : ℕ) + 1)) γ x
  | 0, hK, _, _ => by omega
  | 1, hK, _, _ => by omega
  | 2, _, ρ, hmean => by
      have h_eq : ∀ x : ℝ, bumpApprox1D χ γ 2 ρ x =
          ρ 0 * (1 - Real.sigmoid ((x - χ 1) / γ)) +
            ρ 1 * Real.sigmoid ((x - χ 1) / γ) := fun x ↦ by
        rw [bumpApprox1D_apply, Fin.sum_univ_two]
        have h0 : bumpBasis χ γ 2 0 x = 1 - Real.sigmoid ((x - χ 1) / γ) :=
          bumpBasis_zero χ γ (le_rfl) rfl x
        have h1 : bumpBasis χ γ 2 1 x = Real.sigmoid ((x - χ 1) / γ) := by
          simpa using bumpBasis_last χ γ (le_rfl) (k := (1 : Fin 2)) rfl x
        rw [h0, h1]
      simp_rw [h_eq] at hmean
      refine ⟨fun _ ↦ ρ 0, fun x ↦ ?_⟩
      rw [h_eq x, eq_mul_tpnnBasis1D_of_integral_eq_zero μ₀ hmean x]
      simp
  | n + 3, _, ρ, hmean => by
      simp_rw [bumpApprox1D_apply] at hmean
      obtain ⟨κ, η, τ, h_deq, h_κ0, h_tail0⟩ :=
        lemma_decomp (by omega : 3 ≤ n + 3) χ γ ρ hmean
      have h_κ0' : ∫ x, bumpApprox1D χ γ (n + 2) κ x ∂μ₀ = 0 := by
        simpa [bumpApprox1D_apply] using h_κ0
      obtain ⟨β₀, hβ₀⟩ :=
        exists_tpnn_of_zero_expectation_bumpApprox1D χ γ (by omega : 2 ≤ n + 2) κ h_κ0'
      let β : Fin (n + 2) → ℝ := Fin.snoc β₀ η
      refine ⟨β, fun x ↦ ?_⟩
      rw [bumpApprox1D_apply, h_deq x]
      have h1 : ∑ t : Fin (n + 2), κ t * bumpBasis χ γ (n + 2) t x =
          ∑ k : Fin (n + 1), β₀ k * tpnnBasis1D μ₀ (χ ((k : ℕ) + 1)) γ x := by
        simpa [bumpApprox1D_apply] using hβ₀ x
      have h2 : η * (1 - Real.sigmoid ((x - χ (n + 2)) / γ)) +
          τ * Real.sigmoid ((x - χ (n + 2)) / γ) =
          η * tpnnBasis1D μ₀ (χ (n + 2)) γ x :=
        eq_mul_tpnnBasis1D_of_integral_eq_zero μ₀ h_tail0 x
      change (∑ t : Fin (n + 2), κ t * bumpBasis χ γ (n + 2) t x) +
          (η * (1 - Real.sigmoid ((x - χ (n + 2)) / γ)) +
            τ * Real.sigmoid ((x - χ (n + 2)) / γ)) =
        ∑ k : Fin (n + 2), β k * tpnnBasis1D μ₀ (χ ((k : ℕ) + 1)) γ x
      rw [h1, h2]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp [β]

end LemmaDecomp

section DecompMatrix

/-- Explicit linear decomposition matrix converting zero-mean bump expansions of `K` cells into
1D TPNN coefficients on `K - 1` neurons. -/
def bumpDecompMatrix (μ₀ : Measure ℝ) (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (m : Fin (K - 1)) (k : Fin K) : ℝ :=
  if (k : ℕ) = (m : ℕ) then tpnnEta μ₀ (χ ((m : ℕ) + 1)) γ
  else if (k : ℕ) = (m : ℕ) + 1 then -tpnnEta μ₀ (χ ((m : ℕ) + 1)) γ
  else 0

/-- Unfolding lemma for `bumpDecompMatrix`. -/
lemma bumpDecompMatrix_def (μ₀ : Measure ℝ) (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (m : Fin (K - 1)) :
    bumpDecompMatrix μ₀ χ γ K m = fun (k : Fin K) ↦
      if (k : ℕ) = (m : ℕ) then tpnnEta μ₀ (χ ((m : ℕ) + 1)) γ
      else if (k : ℕ) = (m : ℕ) + 1 then -tpnnEta μ₀ (χ ((m : ℕ) + 1)) γ
      else 0 := rfl

/-- Pointwise evaluation of `bumpDecompMatrix`. -/
@[simp, grind =]
lemma bumpDecompMatrix_apply (μ₀ : Measure ℝ) (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (m : Fin (K - 1)) (k : Fin K) :
    bumpDecompMatrix μ₀ χ γ K m k =
      if (k : ℕ) = (m : ℕ) then tpnnEta μ₀ (χ ((m : ℕ) + 1)) γ
      else if (k : ℕ) = (m : ℕ) + 1 then -tpnnEta μ₀ (χ ((m : ℕ) + 1)) γ
      else 0 := rfl

/-- Linear TPNN weights obtained by multiplying `bumpDecompMatrix` against bump weights `ρ`. -/
def bumpDecompWeights (μ₀ : Measure ℝ) (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (ρ : Fin K → ℝ) (m : Fin (K - 1)) : ℝ :=
  ∑ k : Fin K, bumpDecompMatrix μ₀ χ γ K m k * ρ k

/-- Unfolding lemma for `bumpDecompWeights`. -/
lemma bumpDecompWeights_def (μ₀ : Measure ℝ) (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (ρ : Fin K → ℝ) :
    bumpDecompWeights μ₀ χ γ K ρ = fun m ↦
      ∑ k : Fin K, bumpDecompMatrix μ₀ χ γ K m k * ρ k := rfl

/-- Pointwise evaluation of `bumpDecompWeights`. -/
@[simp, grind =]
lemma bumpDecompWeights_apply (μ₀ : Measure ℝ) (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (ρ : Fin K → ℝ) (m : Fin (K - 1)) :
    bumpDecompWeights μ₀ χ γ K ρ m =
      ∑ k : Fin K, bumpDecompMatrix μ₀ χ γ K m k * ρ k := rfl

/-- Simplified expression `tpnnBasis1D μ₀ b γ x = 1 - σ((x - b) / γ) / tpnnEta μ₀ b γ`. -/
lemma tpnnBasis1D_eq_one_sub_sigmoid_div_tpnnEta (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (b γ x : ℝ) :
    tpnnBasis1D μ₀ b γ x = 1 - Real.sigmoid ((x - b) / γ) / tpnnEta μ₀ b γ := by
  rw [tpnnBasis1D_apply, tpnnC_def]
  have hη : tpnnEta μ₀ b γ ≠ 0 := (tpnnEta_pos μ₀ b γ).ne'
  field_simp
  ring

/-- Centered bump basis identity: `ℓ_k(x) - E[ℓ_k]` is an exact linear combination of the `K - 1`
1D TPNN neurons with coefficients from `bumpDecompMatrix`. -/
lemma bumpBasis_sub_integral_eq_sum_decompMatrix (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} (hK : 2 ≤ K) (k : Fin K) (x : ℝ) :
    bumpBasis χ γ K k x - ∫ y, bumpBasis χ γ K k y ∂μ₀ =
      ∑ m : Fin (K - 1),
        bumpDecompMatrix μ₀ χ γ K m k * tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x := by
  let F : ℕ → ℝ := fun n ↦
    if n = 0 then 0
    else if K ≤ n then 0
    else tpnnEta μ₀ (χ n) γ - Real.sigmoid ((x - χ n) / γ)
  have hterm : ∀ m : Fin (K - 1),
      bumpDecompMatrix μ₀ χ γ K m k * tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x =
        (if (m : ℕ) = (k : ℕ) then F ((k : ℕ) + 1) else 0) -
          (if (m : ℕ) + 1 = (k : ℕ) then F (k : ℕ) else 0) := fun m ↦ by
    have hη : tpnnEta μ₀ (χ ((m : ℕ) + 1)) γ ≠ 0 :=
      (tpnnEta_pos μ₀ (χ ((m : ℕ) + 1)) γ).ne'
    have hm_prod : tpnnEta μ₀ (χ ((m : ℕ) + 1)) γ * tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x =
        F ((m : ℕ) + 1) := by
      have hm2 : ¬ K ≤ (m : ℕ) + 1 := by omega
      rw [tpnnBasis1D_eq_one_sub_sigmoid_div_tpnnEta, mul_sub, mul_one, mul_div_cancel₀ _ hη]
      simp [F, hm2]
    rw [bumpDecompMatrix_apply]
    by_cases h1 : (k : ℕ) = (m : ℕ)
    · rw [h1]
      have hne : (m : ℕ) + 1 ≠ (m : ℕ) := by omega
      simp only [hne, ↓reduceIte, hm_prod, sub_zero]
    · by_cases h2 : (k : ℕ) = (m : ℕ) + 1
      · rw [h2]
        have hne1 : (m : ℕ) + 1 ≠ (m : ℕ) := by omega
        have hne2 : (m : ℕ) ≠ (m : ℕ) + 1 := by omega
        simp only [hne1, hne2, ↓reduceIte, neg_mul, hm_prod, zero_sub]
      · have h1' : (m : ℕ) ≠ (k : ℕ) := fun h ↦ h1 h.symm
        have h2' : (m : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ h2 h.symm
        simp only [h1, h2, h1', h2', ↓reduceIte, zero_mul, sub_self]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 : ∑ m : Fin (K - 1), (if (m : ℕ) = (k : ℕ) then F ((k : ℕ) + 1) else 0) =
      F ((k : ℕ) + 1) := by
    by_cases hk : (k : ℕ) < K - 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro m _ hm
        have : (m : ℕ) ≠ (k : ℕ) := fun h ↦ hm (Fin.ext h)
        simp [this]
      · simp
    · have hFK : F ((k : ℕ) + 1) = 0 := by
        have hKle : K ≤ (k : ℕ) + 1 := by omega
        simp [F, hKle]
      rw [hFK, Finset.sum_eq_zero]
      intro m _
      have : (m : ℕ) ≠ (k : ℕ) := by omega
      simp [this]
  have hsum2 : ∑ m : Fin (K - 1), (if (m : ℕ) + 1 = (k : ℕ) then F (k : ℕ) else 0) =
      F (k : ℕ) := by
    by_cases hk : 0 < (k : ℕ)
    · have hk' : (k : ℕ) - 1 < K - 1 := by omega
      rw [Finset.sum_eq_single ⟨(k : ℕ) - 1, hk'⟩]
      · have heq : (k : ℕ) - 1 + 1 = (k : ℕ) := by omega
        simp [heq]
      · intro m _ hm
        have hm' : (m : ℕ) ≠ (k : ℕ) - 1 := fun h ↦ hm (Fin.ext h)
        have hne : (m : ℕ) + 1 ≠ (k : ℕ) := by omega
        simp [hne]
      · simp
    · have hk0 : (k : ℕ) = 0 := by omega
      simp [F, hk0]
  rw [hsum1, hsum2]
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hk0
  · have h_bb : ∀ y, bumpBasis χ γ K k y = 1 - Real.sigmoid ((y - χ 1) / γ) := fun y ↦
      bumpBasis_zero χ γ hK hk0 y
    simp_rw [h_bb]
    rw [integral_sub (integrable_const (1 : ℝ)) (integrable_sigmoid_shift μ₀ (χ 1) γ),
      integral_const, probReal_univ, one_smul, hk0, zero_add]
    change (1 - Real.sigmoid ((x - χ 1) / γ)) - (1 - tpnnEta μ₀ (χ 1) γ) = F 1 - F 0
    have hK1 : ¬ K ≤ 1 := by omega
    simp [F, hK1]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.isLt) with hk1 | hk1
    · have h_bb : ∀ y, bumpBasis χ γ K k y = Real.sigmoid ((y - χ (K - 1)) / γ) := fun y ↦
        bumpBasis_last χ γ hK hk1 y
      simp_rw [h_bb]
      have hk_succ : (k : ℕ) + 1 = K := by omega
      have hk_eq : (k : ℕ) = K - 1 := by omega
      rw [hk_succ, hk_eq]
      change Real.sigmoid ((x - χ (K - 1)) / γ) - tpnnEta μ₀ (χ (K - 1)) γ =
        F K - F (K - 1)
      have hKm : K - 1 ≠ 0 := by omega
      have hKle : ¬ K ≤ K - 1 := by omega
      simp [F, hKm, hKle]
    · have h_bb : ∀ y, bumpBasis χ γ K k y =
          Real.sigmoid ((y - χ k) / γ) - Real.sigmoid ((y - χ (k + 1)) / γ) := fun y ↦
        bumpBasis_mid χ γ hk0 hk1 y
      simp_rw [h_bb]
      rw [integral_sub (integrable_sigmoid_shift μ₀ (χ k) γ)
        (integrable_sigmoid_shift μ₀ (χ (k + 1)) γ)]
      change (Real.sigmoid ((x - χ k) / γ) - Real.sigmoid ((x - χ (k + 1)) / γ)) -
        (tpnnEta μ₀ (χ k) γ - tpnnEta μ₀ (χ (k + 1)) γ) = F ((k : ℕ) + 1) - F (k : ℕ)
      have hk0' : (k : ℕ) ≠ 0 := hk0.ne'
      have hnot₁ : ¬ K ≤ (k : ℕ) := not_le.mpr k.isLt
      have hnot₂ : ¬ K ≤ (k : ℕ) + 1 := not_le.mpr hk1
      simp [F, hk0', hnot₁, hnot₂]
      ring

/-- Closed-form TPNN representation of any zero-mean 1D bump approximation via
`bumpDecompWeights`. -/
lemma bumpApprox1D_eq_sum_tpnn_linear {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} (hK : 2 ≤ K) (ρ : Fin K → ℝ)
    (hmean : ∑ k : Fin K, ρ k * (∫ y, bumpBasis χ γ K k y ∂μ₀) = 0) (x : ℝ) :
    bumpApprox1D χ γ K ρ x =
      ∑ m : Fin (K - 1),
        bumpDecompWeights μ₀ χ γ K ρ m * tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x := by
  calc
    bumpApprox1D χ γ K ρ x
      = ∑ k : Fin K, ρ k * bumpBasis χ γ K k x -
          ∑ k : Fin K, ρ k * (∫ y, bumpBasis χ γ K k y ∂μ₀) := by
        rw [bumpApprox1D_apply, hmean, sub_zero]
    _ = ∑ k : Fin K, ρ k * (bumpBasis χ γ K k x - ∫ y, bumpBasis χ γ K k y ∂μ₀) := by
        rw [← Finset.sum_sub_distrib]
        congr 1 with k; ring
    _ = ∑ k : Fin K, ρ k * ∑ m : Fin (K - 1),
          bumpDecompMatrix μ₀ χ γ K m k * tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x := by
        congr 1 with k
        rw [bumpBasis_sub_integral_eq_sum_decompMatrix μ₀ χ γ hK k x]
    _ = ∑ k : Fin K, ∑ m : Fin (K - 1),
          (bumpDecompMatrix μ₀ χ γ K m k * ρ k) * tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x := by
        congr 1 with k
        rw [Finset.mul_sum]
        congr 1 with m; ring
    _ = ∑ m : Fin (K - 1),
          (∑ k : Fin K, bumpDecompMatrix μ₀ χ γ K m k * ρ k) *
            tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x := by
        rw [Finset.sum_comm]
        congr 1 with m
        rw [Finset.sum_mul]
    _ = ∑ m : Fin (K - 1),
          bumpDecompWeights μ₀ χ γ K ρ m * tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x := rfl

end DecompMatrix

section OneDimApproximation

/-- Explicit one-dimensional TPNN approximation with non-strict rate `L * oneDimErrorConst /
(K_j + 1)` using `quantilePartition` nodes and `bumpDecompWeights`. -/
theorem oneDim_tpnn_approx_explicit {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU)
    {L : ℝ≥0} {g₀ : ℝ → ℝ} (hLip : LipschitzOnWith L g₀ (Set.Icc a b))
    (hg₀ : ∫ x in Set.Icc a b, g₀ x ∂μ₀ = 0)
    {K_j : ℕ} (hKj : 1 ≤ K_j) :
    let K := K_j + 1
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    let β := bumpDecompWeights μ₀ χ γ K (bumpCoeff μ₀ χ γ K g₀)
    ∀ x ∈ Set.Icc a b,
      |g₀ x - ∑ m : Fin K_j, β m * tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x| ≤
        (L : ℝ) * oneDimErrorConst a b pL pU / ((K_j : ℝ) + 1) := by
  intro K χ γ β x hx
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hK1 : 1 ≤ K := by omega
  have hae_Icc : ∀ᵐ y ∂μ₀, y ∈ Set.Icc a b := ae_mem_Icc_of_withDensity_Icc hμ
  have hg_aem : AEStronglyMeasurable g₀ μ₀ := by
    have hrest : μ₀.restrict (Set.Icc a b) = μ₀ :=
      Measure.restrict_eq_self_of_ae_mem hae_Icc
    rw [← hrest]
    exact hLip.continuousOn.aestronglyMeasurable measurableSet_Icc
  have hg_int : Integrable g₀ μ₀ := by
    refine Integrable.of_bound hg_aem (|g₀ a| + (L : ℝ) * (b - a)) ?_
    filter_upwards [hae_Icc] with y hy
    have hd : |g₀ y - g₀ a| ≤ (L : ℝ) * |y - a| := by
      simpa [Real.dist_eq] using hLip.dist_le_mul y hy a ⟨le_rfl, hab.le⟩
    have hya : |y - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
    rw [Real.norm_eq_abs]
    have h1 : |g₀ y| ≤ |g₀ a| + |g₀ y - g₀ a| := by
      simpa [add_comm] using abs_add_le (g₀ y - g₀ a) (g₀ a)
    nlinarith [NNReal.coe_nonneg L]
  have hg_mean : ∫ y, g₀ y ∂μ₀ = 0 := by
    rw [← setIntegral_eq_integral_of_measure_compl_eq_zero (measure_compl_Icc_eq_zero hμ)]
    exact hg₀
  have hsum0 : ∑ k : Fin K, bumpCoeff μ₀ χ γ K g₀ k * (∫ y, bumpBasis χ γ K k y ∂μ₀) = 0 :=
    sum_bumpCoeff_mul_integral_eq_zero χ γ hK1 hg_int hg_mean
      fun k ↦ integral_bumpBasis_pos hμ hab hpL hρm hρb hK1 k
  have heq : bumpApprox1D χ γ K (bumpCoeff μ₀ χ γ K g₀) x =
      ∑ m : Fin K_j, β m * tpnnBasis1D μ₀ (χ ((m : ℕ) + 1)) γ x := by
    exact bumpApprox1D_eq_sum_tpnn_linear χ γ hK (bumpCoeff μ₀ χ γ K g₀) hsum0 x
  rw [← heq]
  have hbd := oneDim_bump_error_bound hμ hab hpL hρm hρb hLip hK hx
  have hrate : (L : ℝ) * oneDimErrorConst a b pL pU / (K : ℝ) =
      (L : ℝ) * oneDimErrorConst a b pL pU / ((K_j : ℝ) + 1) := by
    dsimp [K]
    push_cast
    rfl
  exact hbd.trans_eq hrate

/-- One-dimensional case (`|S| = 1`) of Theorem 3.3 (`\label{thm_approx}`): any `L`-Lipschitz
function `g₀` on `[a, b]` with zero expectation under a bounded-density probability measure `μ₀` is
approximated uniformly on `[a, b]` by `K_j` 1D TPNN neurons within `C / (K_j + 1)`. -/
theorem oneDim_tpnn_approx {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU)
    {L : ℝ≥0} {g₀ : ℝ → ℝ} (hLip : LipschitzOnWith L g₀ (Set.Icc a b))
    (hg₀ : ∫ x in Set.Icc a b, g₀ x ∂μ₀ = 0) :
    ∃ C > 0, ∀ K_j : ℕ, 1 ≤ K_j →
      ∃ (β b' γ' : Fin K_j → ℝ), (∀ k, 0 < γ' k) ∧
        ∀ x ∈ Set.Icc a b,
          |g₀ x - ∑ k : Fin K_j, β k * tpnnBasis1D μ₀ (b' k) (γ' k) x| <
            C / ((K_j : ℝ) + 1) := by
  have hpLU : pL ≤ pU := (hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2
  have herr_pos : 0 < oneDimErrorConst a b pL pU := oneDimErrorConst_pos hab hpL hpLU
  refine ⟨((L : ℝ) + 1) * oneDimErrorConst a b pL pU,
    mul_pos (by positivity) herr_pos, fun K_j hKj ↦ ?_⟩
  let K : ℕ := K_j + 1
  let χ := quantilePartition μ₀ a b K
  let γ : ℝ := (K : ℝ)⁻¹ ^ 3
  refine ⟨bumpDecompWeights μ₀ χ γ K (bumpCoeff μ₀ χ γ K g₀),
    fun m ↦ χ ((m : ℕ) + 1), fun _ ↦ γ, fun _ ↦ pow_pos (inv_pos.mpr (by positivity)) 3,
    fun x hx ↦ ?_⟩
  have hbd := oneDim_tpnn_approx_explicit hμ hab hpL hρm hρb hLip hg₀ hKj x hx
  have hlt : (L : ℝ) * oneDimErrorConst a b pL pU / ((K_j : ℝ) + 1) <
      ((L : ℝ) + 1) * oneDimErrorConst a b pL pU / ((K_j : ℝ) + 1) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    linarith [herr_pos]
  exact hbd.trans_lt hlt

/-- Singleton-subset (`|S| = 1`) form of Theorem 3.3 (`\label{thm_approx}`) expressed directly on
`SumToZero` and `tpnnComponent`. -/
theorem singleton_tpnn_approx {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset (Fin p)) (hS : S.card = 1)
    (a b pL pU : S → ℝ) (ρ : S → ℝ → ℝ)
    (hX : ∀ j : S, X j.1 = Set.Icc (a j) (b j))
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {L : ℝ≥0} {g₀S : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g₀S {z : S → ℝ | ∀ j : S, z j ∈ X j.1})
    (hsz : SumToZero X μ S g₀S) :
    ∃ C_S > 0, ∀ K_S : ℕ, 1 ≤ K_S →
      ∃ (β : Fin K_S → ℝ) (b' γ' : Fin K_S → S → ℝ), (∀ k j, 0 < γ' k j) ∧
        ∀ z : S → ℝ, (∀ j : S, z j ∈ X j.1) →
          |g₀S z - tpnnComponent μ S K_S β b' γ' z| <
            C_S * ((S.card : ℝ) / ((K_S : ℝ) ^ (1 / (S.card : ℝ)) + 1)) := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hS
  let i₀ : S := ⟨j₀, by simp [hj₀]⟩
  have huniq : ∀ j : S, j = i₀ := fun j ↦ Subtype.ext (by
    have hj : j.1 ∈ ({j₀} : Finset (Fin p)) := hj₀ ▸ j.2
    exact Finset.mem_singleton.mp hj)
  let g₁ : ℝ → ℝ := fun t ↦ g₀S (fun _ ↦ t)
  have hLip₁ : LipschitzOnWith L g₁ (Set.Icc (a i₀) (b i₀)) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hz₁ : (fun _ : S ↦ t₁) ∈ {z : S → ℝ | ∀ j : S, z j ∈ X j.1} := fun j ↦ by
      rw [huniq j, hX i₀]; exact ht₁
    have hz₂ : (fun _ : S ↦ t₂) ∈ {z : S → ℝ | ∀ j : S, z j ∈ X j.1} := fun j ↦ by
      rw [huniq j, hX i₀]; exact ht₂
    have hd := hLip.dist_le_mul (fun _ ↦ t₁) hz₁ (fun _ ↦ t₂) hz₂
    have hpi : dist (fun _ : S ↦ t₁) (fun _ : S ↦ t₂) ≤ dist t₁ t₂ :=
      (dist_pi_le_iff (dist_nonneg)).mpr fun _ ↦ le_rfl
    exact hd.trans (mul_le_mul_of_nonneg_left hpi L.2)
  have hg₁_int : ∫ t in Set.Icc (a i₀) (b i₀), g₁ t ∂(μ i₀.1) = 0 := by
    have h0 := hsz i₀ (fun _ ↦ a i₀) fun i hi ↦ absurd (huniq i) hi
    rw [hX i₀] at h0
    have hfun : (fun t ↦ g₀S (Function.update (fun _ : S ↦ a i₀) i₀ t)) = g₁ := by
      ext t; congr 1; ext j; rw [huniq j, Function.update_self]
    rwa [hfun] at h0
  obtain ⟨C, hC, happrox⟩ := oneDim_tpnn_approx (hμ i₀) (hab i₀) (hpL i₀) (hρm i₀) (hρb i₀)
    hLip₁ hg₁_int
  refine ⟨C, hC, fun K_S hKS ↦ ?_⟩
  obtain ⟨β, b₁, γ₁, hγ₁, hbd⟩ := happrox K_S hKS
  refine ⟨β, fun k _ ↦ b₁ k, fun k _ ↦ γ₁ k, fun k _ ↦ hγ₁ k, fun z hz ↦ ?_⟩
  have hzi : z i₀ ∈ Set.Icc (a i₀) (b i₀) := by rw [← hX i₀]; exact hz i₀
  have hz_eq : z = fun _ ↦ z i₀ := by ext j; rw [huniq j]
  have h_comp : tpnnComponent μ S K_S β (fun k _ ↦ b₁ k) (fun k _ ↦ γ₁ k) z =
      ∑ k : Fin K_S, β k * tpnnBasis1D (μ i₀.1) (b₁ k) (γ₁ k) (z i₀) := by
    rw [tpnnComponent_apply]
    congr 1 with k
    rw [tpnnBasis_apply]
    have huniv : (Finset.univ : Finset S) = {i₀} := by
      ext j; simp [huniq j]
    rw [huniv, Finset.prod_singleton]
  have hrate : C * ((S.card : ℝ) / ((K_S : ℝ) ^ (1 / (S.card : ℝ)) + 1)) =
      C / ((K_S : ℝ) + 1) := by
    rw [hS]
    norm_num
    ring
  rw [h_comp, hrate]
  nth_rw 1 [hz_eq]
  exact hbd (z i₀) hzi

end OneDimApproximation

end Papers.arxiv_2502_15215
