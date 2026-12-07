module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "A
   Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms", arXiv:2508.21022
   (v3), https://arxiv.org/abs/2508.21022v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2508_21022.SVSExpectation

import Mathlib.Analysis.PSeries

/-!
# Global Convergence of SVS-SNG and LLQ Residual Growth Condition

This module formalizes the second-moment variance bound for regularized subsampled natural
gradient steps (Lemma D.1), the diminishing-step-size stochastic gradient convergence theorem of
Bottou–Curtis–Nocedal (2018, Theorem 4.10) under standard Lean axioms, the global convergence
theorem for squared-volume-sampled SNG (Theorem 4.2), the residual growth bound for linear
least-quadratics (Proposition D.2), and a concrete `Fin 2` non-vacuity witness for
`arXiv:2508.21022v3`.

## Main declarations

1. **Lemma D.1 and Appendix D moment bounds**:
   `norm_regPinv_toEuclideanLin_sq_le`, `norm_regPinv_subVec_sq_le_subVec`,
   `norm_regPinv_subVec_sq_le`, `integral_norm_sq_regPinv_subVec_le`,
   `integral_svsPMF_norm_sq_regPinv_subVec_le`, `norm_integral_svsPMF_regPinv_subVec_le`,
   `inv_trace_mul_norm_sq_le_inner_svsPMF_regPinv_subVec`, `trace_mul_transpose_add_smul_le`.
2. **Bottou–Curtis–Nocedal Theorem 4.10**: `bottou_curtis_nocedal_thm_4_10`.
3. **Theorem 4.2**: `svs_sng_global_convergence`.
4. **Proposition D.2**: `exists_llqResidual_norm_sq_le_of_posDef`.
5. **Non-vacuity witness**: `sng_global_convergence_fin_two_witness`.

## Source correspondence

- `arXiv:2508.21022v3`, Section 4, Theorem 4.2:
  `svs_sng_global_convergence`.
- `arXiv:2508.21022v3`, Appendix D: Lemma D.1, Bottou–Curtis–Nocedal (2018) Theorem 4.10, and
  Proposition D.2.
-/

public section

namespace Papers.arxiv_2508_21022

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder
open scoped NNReal

/-! ### 1. Finite-Support PMF Integration Helpers and Lemma D.1 -/

private lemma sum_toReal_pmf_univ {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum : ∑' a : α, μ a = 1 := μ.tsum_coe
  rw [tsum_eq_sum (s := Finset.univ) fun a ha ↦ (ha (Finset.mem_univ a)).elim] at htsum
  have hreal := congrArg ENNReal.toReal htsum
  rwa [ENNReal.toReal_sum fun a _ ↦ μ.apply_ne_top a, ENNReal.toReal_one] at hreal

private lemma sum_toReal_pmf_of_support_finite {α : Type*} (p : PMF α) (hp : p.support.Finite) :
    ∑ a ∈ hp.toFinset, (p a).toReal = 1 := by
  have htsum : ∑' a : α, p a = 1 := p.tsum_coe
  rw [tsum_eq_sum fun a ha ↦ (p.apply_eq_zero_iff a).mpr fun hm ↦
    ha (hp.mem_toFinset.mpr hm)] at htsum
  have hreal := congrArg ENNReal.toReal htsum
  rwa [ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, ENNReal.toReal_one] at hreal

private lemma integral_const_pmf_toMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) (c : ℝ) :
    ∫ _a, c ∂p.toMeasure = c := by
  rw [p.integral_toMeasure_eq_sum_of_support_finite hp fun _ ↦ c]
  simp only [smul_eq_mul, ← Finset.sum_mul, sum_toReal_pmf_of_support_finite p hp, one_mul]

private lemma inner_integral_pmf_toMeasure {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (hp : p.support.Finite) (v : E) (f : α → E) :
    ∫ a, ⟪v, f a⟫_ℝ ∂p.toMeasure = ⟪v, ∫ a, f a ∂p.toMeasure⟫_ℝ := by
  rw [p.integral_toMeasure_eq_sum_of_support_finite hp,
    p.integral_toMeasure_eq_sum_of_support_finite hp, inner_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_smul_right, smul_eq_mul]

private lemma integral_mono_of_support_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) {f g : α → ℝ}
    (hle : ∀ x ∈ p.support, f x ≤ g x) :
    ∫ x, f x ∂p.toMeasure ≤ ∫ x, g x ∂p.toMeasure := by
  rw [p.integral_toMeasure_eq_sum_of_support_finite hp f,
    p.integral_toMeasure_eq_sum_of_support_finite hp g]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  simp only [smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hle x (hp.mem_toFinset.mp hx)) ENNReal.toReal_nonneg

private lemma integral_nonneg_of_support_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) {f : α → ℝ}
    (hf : ∀ x ∈ p.support, 0 ≤ f x) :
    0 ≤ ∫ x, f x ∂p.toMeasure := by
  have hz : ∫ _x, (0 : ℝ) ∂p.toMeasure = 0 := integral_zero α ℝ
  rw [← hz]
  exact integral_mono_of_support_finite p hp hf

/-- Pointwise quadratic norm bound `‖A^{+(λ)} y‖² ≤ (1 / λ) ‖y‖²` for `0 < λ`. -/
theorem norm_regPinv_toEuclideanLin_sq_le {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin k)) :
    ‖(regPinv A lam).toEuclideanLin y‖ ^ 2 ≤ (1 / lam) * ‖y‖ ^ 2 := by
  let M : Matrix (Fin k) (Fin k) ℝ := A * Aᵀ + lam • 1
  have hAAt : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Aᵀ
  have hM_pd : M.PosDef := (Matrix.PosDef.one.smul hlam).posSemidef_add hAAt
  have hreg : regPinv A lam = Aᵀ * M⁻¹ := by
    rw [regPinv_def, Matrix.IsUnit.pinv_eq_inv hM_pd.isUnit]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, hreg]
  exact Matrix.dotProduct_mulVec_add_smul_inv_sq_le A hlam y.ofLp

/-- Pointwise variance bound `‖J_S^{+(λ)} r_S‖² ≤ (1 / λ) ‖r_S‖²` for every mini-batch `S` when
`0 < λ`. -/
theorem norm_regPinv_subVec_sq_le_subVec {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (S : RowBatch m k) (r : EuclideanSpace ℝ (Fin m)) :
    ‖(regPinv (subMat S J) lam).toEuclideanLin (subVec S r)‖ ^ 2 ≤
      (1 / lam) * ‖subVec S r‖ ^ 2 :=
  norm_regPinv_toEuclideanLin_sq_le (subMat S J) hlam (subVec S r)

/-- Pointwise variance bound `‖J_S^{+(λ)} r_S‖² ≤ (1 / λ) ‖r‖²` for every mini-batch `S` when
`0 < λ`. -/
theorem norm_regPinv_subVec_sq_le {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (S : RowBatch m k) (r : EuclideanSpace ℝ (Fin m)) :
    ‖(regPinv (subMat S J) lam).toEuclideanLin (subVec S r)‖ ^ 2 ≤ (1 / lam) * ‖r‖ ^ 2 :=
  (norm_regPinv_subVec_sq_le_subVec J hlam S r).trans
    (mul_le_mul_of_nonneg_left (norm_subVec_sq_le S r) (one_div_nonneg.mpr hlam.le))

/-- Expectation bound `E_{S ∼ μ}[‖J_S^{+(λ)} r_S‖²] ≤ (1 / λ) ‖r‖²` valid for any mini-batch
distribution `μ : PMF (RowBatch m k)` when `0 < λ`. -/
theorem integral_norm_sq_regPinv_subVec_le {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) (r : EuclideanSpace ℝ (Fin m)) :
    ∫ S, ‖(regPinv (subMat S J) lam).toEuclideanLin (subVec S r)‖ ^ 2 ∂μ.toMeasure ≤
      (1 / lam) * ‖r‖ ^ 2 := by
  rw [integral_rowBatch_eq_sum]
  calc ∑ S : RowBatch m k,
          (μ S).toReal • ‖(regPinv (subMat S J) lam).toEuclideanLin (subVec S r)‖ ^ 2
      ≤ ∑ S : RowBatch m k, (μ S).toReal * ((1 / lam) * ‖r‖ ^ 2) := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_regPinv_subVec_sq_le J hlam S r) ENNReal.toReal_nonneg
    _ = (∑ S : RowBatch m k, (μ S).toReal) * ((1 / lam) * ‖r‖ ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = (1 / lam) * ‖r‖ ^ 2 := by rw [sum_toReal_pmf_univ μ, one_mul]

/-- **Lemma D.1**: Under `S ∼ SVS(J, k, λ)` with `0 < λ`, the expected
squared norm of the SNG update direction satisfies `E_S[‖J_S^{+(λ)} r_S‖²] ≤ (1 / λ) ‖r‖²`. -/
theorem integral_svsPMF_norm_sq_regPinv_subVec_le {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (hpart : 0 < svsPartition J k lam)
    (r : EuclideanSpace ℝ (Fin m)) :
    ∫ S, ‖(regPinv (subMat S J) lam).toEuclideanLin (subVec S r)‖ ^ 2
        ∂(svsPMF J k lam hlam.le hpart).toMeasure ≤
      (1 / lam) * ‖r‖ ^ 2 :=
  integral_norm_sq_regPinv_subVec_le (svsPMF J k lam hlam.le hpart) J hlam r

/-- First-moment upper bound (`\label{eq:lambda_max_D}`, condition (4.7b)): under
`S ∼ SVS(J, k, λ)` with `1 ≤ k` and `0 < λ`, `‖E_S[J_S^{+(λ)} r_S]‖ ≤ (1 / λ) ‖Jᵀ r‖`. -/
theorem norm_integral_svsPMF_regPinv_subVec_le {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (hpart : 0 < svsPartition J k lam)
    (r : EuclideanSpace ℝ (Fin m)) :
    ‖∫ S, (regPinv (subMat S J) lam).toEuclideanLin (subVec S r)
        ∂(svsPMF J k lam hlam.le hpart).toMeasure‖ ≤
      (1 / lam) * ‖Jᵀ.toEuclideanLin r‖ := by
  rw [integral_svsPMF_regPinv_subVec_eq hk1 hlam.le hpart r, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply]
  exact norm_sngPrecond_svsPMF_toEuclideanLin_le_inv_lam hk1 hlam hpart (Jᵀ.toEuclideanLin r)

/-- First-moment Rayleigh lower bound (`\label{app:glob}`, condition (4.7a)): under
`S ∼ SVS(J, k, λ)` with `1 ≤ k`, `0 ≤ λ`, and `0 < svsPartition J k lam`,
`(1 / Tr(J Jᵀ + λ I)) ‖Jᵀ r‖² ≤ ⟪Jᵀ r, E_S[J_S^{+(λ)} r_S]⟫`. -/
theorem inv_trace_mul_norm_sq_le_inner_svsPMF_regPinv_subVec {m n k : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) (r : EuclideanSpace ℝ (Fin m)) :
    (1 / (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace) * ‖Jᵀ.toEuclideanLin r‖ ^ 2 ≤
      ⟪Jᵀ.toEuclideanLin r,
        ∫ S, (regPinv (subMat S J) lam).toEuclideanLin (subVec S r)
          ∂(svsPMF J k lam hlam hpart).toMeasure⟫_ℝ := by
  rw [integral_svsPMF_regPinv_subVec_eq hk1 hlam hpart r, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply]
  exact inv_trace_mul_norm_sq_le_inner_sngPrecond_svsPMF hk1 hlam hpart ⟨r, rfl⟩

/-- Trace upper bound `Tr(J Jᵀ + λ I) ≤ n L_v² + m λ` when `‖J x‖ ≤ L_v ‖x‖`. -/
theorem trace_mul_transpose_add_smul_le {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {L_v : ℝ}
    (hJ : ∀ x : EuclideanSpace ℝ (Fin n), ‖J.toEuclideanLin x‖ ≤ L_v * ‖x‖) (lam : ℝ) :
    (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace ≤
      (n : ℝ) * L_v ^ 2 + (m : ℝ) * lam := by
  have htr_lam : (lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace = (m : ℝ) * lam := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  have htr_JJT :
      (J * Jᵀ).trace = ∑ j : Fin n, ‖J.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
    calc (J * Jᵀ).trace
        = ∑ i : Fin m, ∑ j : Fin n, J i j ^ 2 := by
          rw [Matrix.trace]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      _ = ∑ j : Fin n, ∑ i : Fin m, J i j ^ 2 := Finset.sum_comm
      _ = ∑ j : Fin n, ‖J.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          congr 1
          change J i j = (J *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i
          simp [Matrix.mulVec, dotProduct]
  have hcol_le : ∀ j : Fin n,
      ‖J.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 ≤ L_v ^ 2 := by
    intro j
    have he : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    have h1 := hJ (EuclideanSpace.single j 1)
    rw [he, mul_one] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Matrix.trace_add, htr_lam, htr_JJT]
  have hsum : ∑ j : Fin n, ‖J.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 ≤
      (n : ℝ) * L_v ^ 2 := by
    calc ∑ j : Fin n, ‖J.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2
        ≤ ∑ _j : Fin n, L_v ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol_le j
      _ = (n : ℝ) * L_v ^ 2 := by simp
  linarith

/-! ### 2. Bottou–Curtis–Nocedal (2018) Theorem 4.10 -/

private lemma one_step_descent_of_hasLipschitzGrad {n : ℕ} {L_f : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f g) (η : ℝ) (hη : 0 ≤ η)
    (dirPMF : PMF (EuclideanSpace ℝ (Fin n))) (hdir_fin : dirPMF.support.Finite)
    {μ_c M_V M : ℝ} (θ : EuclideanSpace ℝ (Fin n))
    (hfirst : μ_c * ‖g θ‖ ^ 2 ≤ ⟪g θ, ∫ d, d ∂dirPMF.toMeasure⟫_ℝ)
    (hsecond : ∫ d, ‖d‖ ^ 2 ∂dirPMF.toMeasure ≤ M * ‖g θ‖ ^ 2 + M_V) :
    ∫ θ', f θ' ∂(dirPMF.map (fun d ↦ θ - η • d)).toMeasure ≤
      f θ - η * (μ_c - (L_f / 2) * M * η) * ‖g θ‖ ^ 2 + (L_f / 2) * M_V * η ^ 2 := by
  rw [integral_map_toMeasure_of_support_finite dirPMF hdir_fin _ f]
  have hpt : ∀ d, f (θ - η • d) ≤ f θ - η * ⟪g θ, d⟫_ℝ + (L_f / 2) * η ^ 2 * ‖d‖ ^ 2 := by
    intro d
    have h := hf_smooth.apply_le_add_inner_add_div_norm_sq θ (θ - η • d)
    have hsub : θ - η • d - θ = -(η • d) := by abel
    rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hη, mul_pow] at h
    linarith
  have hint_le :
      ∫ d, f (θ - η • d) ∂dirPMF.toMeasure ≤
        ∫ d, (f θ - η * ⟪g θ, d⟫_ℝ + (L_f / 2) * η ^ 2 * ‖d‖ ^ 2) ∂dirPMF.toMeasure :=
    integral_mono_of_support_finite dirPMF hdir_fin fun d _ ↦ hpt d
  have hrhs :
      ∫ d, (f θ - η * ⟪g θ, d⟫_ℝ + (L_f / 2) * η ^ 2 * ‖d‖ ^ 2) ∂dirPMF.toMeasure =
        f θ - η * ⟪g θ, ∫ d, d ∂dirPMF.toMeasure⟫_ℝ +
          (L_f / 2) * η ^ 2 * ∫ d, ‖d‖ ^ 2 ∂dirPMF.toMeasure := by
    rw [← inner_integral_pmf_toMeasure dirPMF hdir_fin (g θ) (fun d ↦ d)]
    rw [dirPMF.integral_toMeasure_eq_sum_of_support_finite hdir_fin,
      dirPMF.integral_toMeasure_eq_sum_of_support_finite hdir_fin,
      dirPMF.integral_toMeasure_eq_sum_of_support_finite hdir_fin]
    simp only [smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc : ∑ x ∈ hdir_fin.toFinset, (dirPMF x).toReal * f θ = f θ := by
      rw [← Finset.sum_mul, sum_toReal_pmf_of_support_finite dirPMF hdir_fin, one_mul]
    have hlin1 : ∑ x ∈ hdir_fin.toFinset, (dirPMF x).toReal * (η * ⟪g θ, x⟫_ℝ) =
        η * ∑ x ∈ hdir_fin.toFinset, (dirPMF x).toReal * ⟪g θ, x⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlin2 : ∑ x ∈ hdir_fin.toFinset, (dirPMF x).toReal * ((L_f / 2) * η ^ 2 * ‖x‖ ^ 2) =
        (L_f / 2) * η ^ 2 * ∑ x ∈ hdir_fin.toFinset, (dirPMF x).toReal * ‖x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hc, hlin1, hlin2]
  have h1 : η * (μ_c * ‖g θ‖ ^ 2) ≤ η * ⟪g θ, ∫ d, d ∂dirPMF.toMeasure⟫_ℝ :=
    mul_le_mul_of_nonneg_left hfirst hη
  have hL_nn : 0 ≤ L_f := hf_smooth.nonneg
  have h2 : (L_f / 2) * η ^ 2 * ∫ d, ‖d‖ ^ 2 ∂dirPMF.toMeasure ≤
      (L_f / 2) * η ^ 2 * (M * ‖g θ‖ ^ 2 + M_V) :=
    mul_le_mul_of_nonneg_left hsecond (by positivity)
  linarith

/-- **Bottou–Curtis–Nocedal (2018) Theorem 4.10** under standard Lean axioms: for an `L_f`-smooth
function `f` bounded below by `f_inf` and a finite-support stochastic direction Markov chain
`θ_{t+1} = θ_t - η_t d_t` satisfying first-moment descent `(4.7a)` and second-moment growth
`(4.8)` with `η_t > 0`, `∑ η_t = ∞`, and `∑ η_t² < ∞`, both the weighted expected squared
gradient norms `∑ η_t E[‖g(θ_t)‖²]` are summable and the weighted trajectory average tends to
`0`. -/
theorem bottou_curtis_nocedal_thm_4_10 {n : ℕ} {L_f : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f g) {f_inf : ℝ} (hf_lb : ∀ θ, f_inf ≤ f θ)
    {η : ℕ → ℝ} (hη_pos : ∀ t, 0 < η t)
    (hη_div : Filter.Tendsto (fun T ↦ ∑ t ∈ Finset.range (T + 1), η t) Filter.atTop Filter.atTop)
    (hη_sq : Summable (fun t ↦ η t ^ 2))
    (dirPMF : ℕ → EuclideanSpace ℝ (Fin n) → PMF (EuclideanSpace ℝ (Fin n)))
    (hdir_fin : ∀ t θ, (dirPMF t θ).support.Finite)
    {μ_c : ℝ} (hμ_pos : 0 < μ_c)
    (hfirst : ∀ t θ, μ_c * ‖g θ‖ ^ 2 ≤ ⟪g θ, ∫ d, d ∂(dirPMF t θ).toMeasure⟫_ℝ)
    {M_V M : ℝ} (hMV : 0 ≤ M_V) (hM : 0 ≤ M)
    (hsecond : ∀ t θ, ∫ d, ‖d‖ ^ 2 ∂(dirPMF t θ).toMeasure ≤ M * ‖g θ‖ ^ 2 + M_V)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let step : ℕ → EuclideanSpace ℝ (Fin n) → PMF (EuclideanSpace ℝ (Fin n)) :=
      fun t θ ↦ (dirPMF t θ).map (fun d ↦ θ - η t • d)
    Summable (fun t ↦ η t * ∫ θ, ‖g θ‖ ^ 2 ∂(markovIterPMF θ₀ step t).toMeasure) ∧
      Filter.Tendsto
        (fun T : ℕ ↦
          ∫ traj,
            (∑ t : Fin (T + 1), η t.1)⁻¹ *
              ∑ t : Fin (T + 1), η t.1 * ‖g (traj t)‖ ^ 2
          ∂(markovTrajPMF θ₀ step T).toMeasure)
        Filter.atTop (nhds 0) := by
  intro step
  have hstep_fin : ∀ t θ, (step t θ).support.Finite :=
    fun t θ ↦ support_finite_map_of_support_finite (dirPMF t θ) (hdir_fin t θ) _
  let G : ℕ → ℝ := fun t ↦ ∫ θ, ‖g θ‖ ^ 2 ∂(markovIterPMF θ₀ step t).toMeasure
  let F : ℕ → ℝ := fun t ↦ ∫ θ, f θ ∂(markovIterPMF θ₀ step t).toMeasure
  have hG_nn : ∀ t, 0 ≤ G t := fun t ↦
    integral_nonneg_of_support_finite _ (support_finite_markovIterPMF θ₀ step hstep_fin t)
      fun θ _ ↦ sq_nonneg _
  have hF_lb : ∀ t, f_inf ≤ F t := by
    intro t
    have hpt_fin := support_finite_markovIterPMF θ₀ step hstep_fin t
    rw [← integral_const_pmf_toMeasure (markovIterPMF θ₀ step t) hpt_fin f_inf]
    exact integral_mono_of_support_finite _ hpt_fin fun θ _ ↦ hf_lb θ
  have hF_step : ∀ t,
      F (t + 1) ≤ F t - η t * (μ_c - (L_f / 2) * M * η t) * G t + (L_f / 2) * M_V * η t ^ 2 := by
    intro t
    have hpt_fin := support_finite_markovIterPMF θ₀ step hstep_fin t
    have hone : ∀ θ,
        ∫ θ', f θ' ∂(step t θ).toMeasure ≤
          f θ - η t * (μ_c - (L_f / 2) * M * η t) * ‖g θ‖ ^ 2 + (L_f / 2) * M_V * η t ^ 2 :=
      fun θ ↦ one_step_descent_of_hasLipschitzGrad hf_smooth (η t) (hη_pos t).le
        (dirPMF t θ) (hdir_fin t θ) θ (hfirst t θ) (hsecond t θ)
    have hmono : F (t + 1) ≤
        ∫ θ, (f θ - η t * (μ_c - (L_f / 2) * M * η t) * ‖g θ‖ ^ 2 + (L_f / 2) * M_V * η t ^ 2)
          ∂(markovIterPMF θ₀ step t).toMeasure := by
      dsimp only [F]
      rw [integral_markovIterPMF_succ θ₀ step hstep_fin t f]
      exact integral_mono_of_support_finite _ hpt_fin fun θ _ ↦ hone θ
    have heval :
        ∫ θ, (f θ - η t * (μ_c - (L_f / 2) * M * η t) * ‖g θ‖ ^ 2 + (L_f / 2) * M_V * η t ^ 2)
            ∂(markovIterPMF θ₀ step t).toMeasure =
          F t - η t * (μ_c - (L_f / 2) * M * η t) * G t + (L_f / 2) * M_V * η t ^ 2 := by
      dsimp only [F, G]
      rw [(markovIterPMF θ₀ step t).integral_toMeasure_eq_sum_of_support_finite hpt_fin,
        (markovIterPMF θ₀ step t).integral_toMeasure_eq_sum_of_support_finite hpt_fin,
        (markovIterPMF θ₀ step t).integral_toMeasure_eq_sum_of_support_finite hpt_fin]
      let c₁ : ℝ := η t * (μ_c - (L_f / 2) * M * η t)
      let c₂ : ℝ := (L_f / 2) * M_V * η t ^ 2
      change ∑ x ∈ hpt_fin.toFinset,
          (markovIterPMF θ₀ step t x).toReal • (f x - c₁ * ‖g x‖ ^ 2 + c₂) =
        (∑ x ∈ hpt_fin.toFinset, (markovIterPMF θ₀ step t x).toReal • f x) -
          c₁ * (∑ x ∈ hpt_fin.toFinset, (markovIterPMF θ₀ step t x).toReal • ‖g x‖ ^ 2) + c₂
      simp only [smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hlin :
          ∑ x ∈ hpt_fin.toFinset, (markovIterPMF θ₀ step t x).toReal * (c₁ * ‖g x‖ ^ 2) =
            c₁ * ∑ x ∈ hpt_fin.toFinset, (markovIterPMF θ₀ step t x).toReal * ‖g x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hc :
          ∑ x ∈ hpt_fin.toFinset, (markovIterPMF θ₀ step t x).toReal * c₂ = c₂ := by
        rw [← Finset.sum_mul, sum_toReal_pmf_of_support_finite _ hpt_fin, one_mul]
      rw [hlin, hc]
    linarith
  have hη_zero : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have hsq_lim : Filter.Tendsto (fun t ↦ η t ^ 2) Filter.atTop (nhds 0) :=
      hη_sq.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun t ↦ ?_
    exact Real.sqrt_sq (hη_pos t).le
  have hL_nn : 0 ≤ L_f := hf_smooth.nonneg
  have hLM_nn : 0 ≤ L_f * M := mul_nonneg hL_nn hM
  have hLM_den : 0 < L_f * M + 1 := by linarith
  have hev : ∀ᶠ t in Filter.atTop, η t < μ_c / (L_f * M + 1) :=
    (tendsto_order.mp hη_zero).2 (μ_c / (L_f * M + 1)) (div_pos hμ_pos hLM_den)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  have hstep_tail : ∀ t, T₀ ≤ t →
      (μ_c / 2) * (η t * G t) ≤ (F t - F (t + 1)) + (L_f / 2) * M_V * η t ^ 2 := by
    intro t ht
    have hle := hF_step t
    have hsmall : (L_f / 2) * M * η t ≤ μ_c / 2 := by
      have h1 : (L_f / 2) * M * η t ≤ (L_f / 2) * M * (μ_c / (L_f * M + 1)) :=
        mul_le_mul_of_nonneg_left (hT₀ t ht).le (by positivity)
      have h2 : L_f * M / (L_f * M + 1) ≤ 1 := (div_le_one hLM_den).mpr (by linarith)
      have h3 : (L_f / 2) * M * (μ_c / (L_f * M + 1)) =
          (μ_c / 2) * (L_f * M / (L_f * M + 1)) := by ring
      rw [h3] at h1
      nlinarith
    have hmul : (μ_c / 2) * (η t * G t) ≤ η t * (μ_c - (L_f / 2) * M * η t) * G t := by
      have h1 : 0 ≤ η t * G t := mul_nonneg (hη_pos t).le (hG_nn t)
      have h2 : μ_c / 2 ≤ μ_c - (L_f / 2) * M * η t := by linarith
      nlinarith
    linarith
  have hshift_sq : Summable (fun k ↦ η (k + T₀) ^ 2) := (summable_nat_add_iff T₀).mpr hη_sq
  have hsum_shift : Summable (fun k ↦ η (k + T₀) * G (k + T₀)) := by
    refine summable_of_sum_range_le (c := ((F T₀ - f_inf) +
        (L_f / 2) * M_V * ∑' k, η (k + T₀) ^ 2) / (μ_c / 2))
      (fun k ↦ mul_nonneg (hη_pos _).le (hG_nn _)) fun N ↦ ?_
    rw [le_div_iff₀ (half_pos hμ_pos), mul_comm, Finset.mul_sum]
    calc ∑ k ∈ Finset.range N, (μ_c / 2) * (η (k + T₀) * G (k + T₀))
        ≤ ∑ k ∈ Finset.range N,
            ((F (k + T₀) - F (k + 1 + T₀)) + (L_f / 2) * M_V * η (k + T₀) ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hidx : k + 1 + T₀ = k + T₀ + 1 := by omega
          rw [hidx]
          exact hstep_tail (k + T₀) (Nat.le_add_left T₀ k)
      _ = (∑ k ∈ Finset.range N, (F (k + T₀) - F (k + 1 + T₀))) +
            (L_f / 2) * M_V * ∑ k ∈ Finset.range N, η (k + T₀) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (F T₀ - F (N + T₀)) + (L_f / 2) * M_V * ∑ k ∈ Finset.range N, η (k + T₀) ^ 2 := by
          have htel :
              ∑ k ∈ Finset.range N, (F (k + T₀) - F (k + 1 + T₀)) = F T₀ - F (N + T₀) := by
            simpa only [zero_add] using Finset.sum_range_sub' (fun k ↦ F (k + T₀)) N
          rw [htel]
      _ ≤ (F T₀ - f_inf) + (L_f / 2) * M_V * ∑' k, η (k + T₀) ^ 2 := by
          have h1 : F T₀ - F (N + T₀) ≤ F T₀ - f_inf := sub_le_sub_left (hF_lb (N + T₀)) _
          have h2 : ∑ k ∈ Finset.range N, η (k + T₀) ^ 2 ≤ ∑' k, η (k + T₀) ^ 2 :=
            hshift_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
          have h3 : (L_f / 2) * M_V * ∑ k ∈ Finset.range N, η (k + T₀) ^ 2 ≤
              (L_f / 2) * M_V * ∑' k, η (k + T₀) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
  have hsum_ηG : Summable (fun t ↦ η t * G t) := (summable_nat_add_iff T₀).mp hsum_shift
  refine ⟨hsum_ηG, ?_⟩
  have htraj_eq : ∀ T : ℕ,
      ∫ traj,
          (∑ t : Fin (T + 1), η t.1)⁻¹ * ∑ t : Fin (T + 1), η t.1 * ‖g (traj t)‖ ^ 2
        ∂(markovTrajPMF θ₀ step T).toMeasure =
      (∑ t ∈ Finset.range (T + 1), η t)⁻¹ * ∑ t ∈ Finset.range (T + 1), η t * G t := by
    intro T
    have hpT := support_finite_markovTrajPMF θ₀ step hstep_fin T
    rw [(markovTrajPMF θ₀ step T).integral_toMeasure_eq_sum_of_support_finite hpT]
    have hpull :
        ∑ traj ∈ hpT.toFinset,
            (markovTrajPMF θ₀ step T traj).toReal •
              ((∑ t : Fin (T + 1), η t.1)⁻¹ * ∑ t : Fin (T + 1), η t.1 * ‖g (traj t)‖ ^ 2) =
          (∑ t : Fin (T + 1), η t.1)⁻¹ *
            ∑ t : Fin (T + 1), η t.1 *
              ∑ traj ∈ hpT.toFinset,
                (markovTrajPMF θ₀ step T traj).toReal * ‖g (traj t)‖ ^ 2 := by
      simp only [smul_eq_mul]
      calc ∑ traj ∈ hpT.toFinset,
              (markovTrajPMF θ₀ step T traj).toReal *
                ((∑ t : Fin (T + 1), η t.1)⁻¹ * ∑ t : Fin (T + 1), η t.1 * ‖g (traj t)‖ ^ 2)
          = (∑ t : Fin (T + 1), η t.1)⁻¹ *
              ∑ traj ∈ hpT.toFinset,
                ∑ t : Fin (T + 1),
                  (markovTrajPMF θ₀ step T traj).toReal * (η t.1 * ‖g (traj t)‖ ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun traj _ ↦ ?_
            rw [← mul_assoc, mul_comm (markovTrajPMF θ₀ step T traj).toReal, mul_assoc,
              Finset.mul_sum]
        _ = (∑ t : Fin (T + 1), η t.1)⁻¹ *
              ∑ t : Fin (T + 1),
                ∑ traj ∈ hpT.toFinset,
                  (markovTrajPMF θ₀ step T traj).toReal * (η t.1 * ‖g (traj t)‖ ^ 2) := by
            rw [Finset.sum_comm]
        _ = (∑ t : Fin (T + 1), η t.1)⁻¹ *
              ∑ t : Fin (T + 1), η t.1 *
                ∑ traj ∈ hpT.toFinset,
                  (markovTrajPMF θ₀ step T traj).toReal * ‖g (traj t)‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun traj _ ↦ by ring
    rw [hpull]
    have hcoord : ∀ t : Fin (T + 1),
        ∑ traj ∈ hpT.toFinset, (markovTrajPMF θ₀ step T traj).toReal * ‖g (traj t)‖ ^ 2 =
          G t.1 := by
      intro t
      have hm := integral_eval_markovTrajPMF θ₀ step hstep_fin T t (fun θ ↦ ‖g θ‖ ^ 2)
      rw [(markovTrajPMF θ₀ step T).integral_toMeasure_eq_sum_of_support_finite hpT] at hm
      simpa only [smul_eq_mul] using hm
    simp_rw [hcoord]
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ η t), Fin.sum_univ_eq_sum_range (fun t ↦ η t * G t)]
  simp_rw [htraj_eq]
  have hupper_lim :
      Filter.Tendsto
        (fun T : ℕ ↦ (∑ t ∈ Finset.range (T + 1), η t)⁻¹ * ∑' t, η t * G t)
        Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range (T + 1), η t)⁻¹)
        Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hη_div
    simpa only [zero_mul] using hinv.mul_const (∑' t, η t * G t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim ?_ ?_
  · intro T
    have hsum_pos : 0 < ∑ t ∈ Finset.range (T + 1), η t :=
      Finset.sum_pos (fun t _ ↦ hη_pos t) ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
    exact mul_nonneg (inv_nonneg.mpr hsum_pos.le)
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hη_pos t).le (hG_nn t))
  · intro T
    have hsum_pos : 0 < ∑ t ∈ Finset.range (T + 1), η t :=
      Finset.sum_pos (fun t _ ↦ hη_pos t) ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
    have hle : ∑ t ∈ Finset.range (T + 1), η t * G t ≤ ∑' t, η t * G t :=
      hsum_ηG.sum_le_tsum (Finset.range (T + 1)) fun t _ ↦ mul_nonneg (hη_pos t).le (hG_nn t)
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsum_pos.le)

/-! ### 3. Theorem 4.2: Global Convergence of SVS-SNG -/

/-- **Theorem 4.2**: Global convergence of squared-volume-sampled
subsampled natural gradient descent (`SVS-SNG`) for parametric optimization `min_θ L(v(θ))`.
Assuming `v` is differentiable and `L_v`-Lipschitz, `L` is differentiable, `L ∘ v` is `L_f`-smooth
and bounded below by `f_inf`, the residual growth condition
`‖r(θ)‖² ≤ C₁ ‖J(θ)ᵀ r(θ)‖² + C₂` holds with `C₁, C₂ > 0`, and diminishing step sizes satisfy
`η_t > 0`, `∑ η_t = ∞`, `∑ η_t² < ∞`, both the weighted expected squared gradient norms are
summable and the weighted trajectory average converges to `0`. -/
theorem svs_sng_global_convergence {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ}
    (hlam : 0 < lam) {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L_v : ℝ≥0} {L_f : ℝ} (hv_diff : Differentiable ℝ v) (hL_diff : Differentiable ℝ L)
    (hv_lip : LipschitzWith L_v v)
    (hcomp_smooth : TauCeti.HasLipschitzGrad L_f (L ∘ v) (gradient (L ∘ v)))
    {f_inf : ℝ} (hf_lb : ∀ θ, f_inf ≤ L (v θ))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hr_bound : ∀ θ,
      ‖paramResidual L v θ‖ ^ 2 ≤
        C₁ * ‖(paramJacobian v θ)ᵀ.toEuclideanLin (paramResidual L v θ)‖ ^ 2 + C₂)
    {η : ℕ → ℝ} (hη_pos : ∀ t, 0 < η t)
    (hη_div : Filter.Tendsto (fun T ↦ ∑ t ∈ Finset.range (T + 1), η t) Filter.atTop Filter.atTop)
    (hη_sq : Summable (fun t ↦ η t ^ 2)) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let μ : EuclideanSpace ℝ (Fin n) → PMF (RowBatch m k) := fun θ ↦
      svsPMF (paramJacobian v θ) k lam hlam.le
        (svsPartition_pos_of_lam_pos (paramJacobian v θ) hkm hlam)
    Summable (fun t ↦ η t *
        ∫ θ, ‖gradient (L ∘ v) θ‖ ^ 2 ∂(sngParamIterPMF L v lam η μ θ₀ t).toMeasure) ∧
      Filter.Tendsto
        (fun T : ℕ ↦
          ∫ traj,
            (∑ t : Fin (T + 1), η t.1)⁻¹ *
              ∑ t : Fin (T + 1), η t.1 * ‖gradient (L ∘ v) (traj t)‖ ^ 2
          ∂(sngParamTrajPMF L v lam η μ θ₀ T).toMeasure)
        Filter.atTop (nhds 0) := by
  intro μ
  have hJ_bound : ∀ θ (x : EuclideanSpace ℝ (Fin n)),
      ‖(paramJacobian v θ).toEuclideanLin x‖ ≤ (L_v : ℝ) * ‖x‖ := by
    intro θ x
    rw [toEuclideanLin_paramJacobian]
    exact ((fderiv ℝ v θ).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hv_lip) (norm_nonneg x))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (hk1.trans hkm))
  have hden_pos : 0 < (n : ℝ) * (L_v : ℝ) ^ 2 + (m : ℝ) * lam := by positivity
  let μ_c : ℝ := ((n : ℝ) * (L_v : ℝ) ^ 2 + (m : ℝ) * lam)⁻¹
  have hμ_pos : 0 < μ_c := inv_pos.mpr hden_pos
  let M : ℝ := C₁ / lam
  let M_V : ℝ := C₂ / lam
  have hM : 0 ≤ M := div_nonneg hC₁.le hlam.le
  have hMV : 0 ≤ M_V := div_nonneg hC₂.le hlam.le
  let dirPMF : ℕ → EuclideanSpace ℝ (Fin n) → PMF (EuclideanSpace ℝ (Fin n)) := fun _ θ ↦
    (μ θ).map (fun S ↦
      (regPinv (subMat S (paramJacobian v θ)) lam).toEuclideanLin
        (subVec S (paramResidual L v θ)))
  have hdir_fin : ∀ t θ, (dirPMF t θ).support.Finite :=
    fun _ θ ↦ support_finite_map_of_support_finite (μ θ) (Set.toFinite _) _
  have hstep_eq :
      (fun t θ ↦ (dirPMF t θ).map (fun d ↦ θ - η t • d)) = sngParamStepPMF L v lam η μ := by
    funext t θ
    rw [sngParamStepPMF_def]
    change ((μ θ).map _).map (fun d ↦ θ - η t • d) = _
    rw [PMF.map_comp]
    congr 1
    funext S
    exact (sngStep_def _ _ _ _ _ _).symm
  have hfirst : ∀ t θ,
      μ_c * ‖gradient (L ∘ v) θ‖ ^ 2 ≤
        ⟪gradient (L ∘ v) θ, ∫ d, d ∂(dirPMF t θ).toMeasure⟫_ℝ := by
    intro _ θ
    have hgrad := gradient_comp_eq_transpose_paramJacobian (hv_diff θ) (hL_diff (v θ))
    have hint_eq : ∫ d, d ∂(dirPMF 0 θ).toMeasure =
        ∫ S, (regPinv (subMat S (paramJacobian v θ)) lam).toEuclideanLin
          (subVec S (paramResidual L v θ)) ∂(μ θ).toMeasure :=
      integral_map_toMeasure_of_support_finite (μ θ) (Set.toFinite _) _ id
    have htr_pos :
        0 < ((paramJacobian v θ) * (paramJacobian v θ)ᵀ +
          lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace := by
      have hpsd : ((paramJacobian v θ) * (paramJacobian v θ)ᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_transpose] using
          Matrix.posSemidef_conjTranspose_mul_self (paramJacobian v θ)ᵀ
      have htr_lam : (lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace = (m : ℝ) * lam := by
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
      rw [Matrix.trace_add, htr_lam]
      have htr_nn : 0 ≤ ((paramJacobian v θ) * (paramJacobian v θ)ᵀ).trace := hpsd.trace_nonneg
      linarith [mul_pos hm_pos hlam]
    have htr_le :
        ((paramJacobian v θ) * (paramJacobian v θ)ᵀ +
          lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace ≤
          (n : ℝ) * (L_v : ℝ) ^ 2 + (m : ℝ) * lam :=
      trace_mul_transpose_add_smul_le (paramJacobian v θ) (hJ_bound θ) lam
    have hinv_le :
        μ_c ≤ 1 / ((paramJacobian v θ) * (paramJacobian v θ)ᵀ +
          lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace := by
      rw [one_div]
      exact inv_anti₀ htr_pos htr_le
    have hray := inv_trace_mul_norm_sq_le_inner_svsPMF_regPinv_subVec (paramJacobian v θ) hk1
      hlam.le (svsPartition_pos_of_lam_pos (paramJacobian v θ) hkm hlam) (paramResidual L v θ)
    rw [hgrad, hint_eq]
    exact (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)).trans hray
  have hsecond : ∀ t θ,
      ∫ d, ‖d‖ ^ 2 ∂(dirPMF t θ).toMeasure ≤ M * ‖gradient (L ∘ v) θ‖ ^ 2 + M_V := by
    intro _ θ
    have hgrad := gradient_comp_eq_transpose_paramJacobian (hv_diff θ) (hL_diff (v θ))
    have hint_eq : ∫ d, ‖d‖ ^ 2 ∂(dirPMF 0 θ).toMeasure =
        ∫ S, ‖(regPinv (subMat S (paramJacobian v θ)) lam).toEuclideanLin
          (subVec S (paramResidual L v θ))‖ ^ 2 ∂(μ θ).toMeasure :=
      integral_map_toMeasure_of_support_finite (μ θ) (Set.toFinite _) _ (fun d ↦ ‖d‖ ^ 2)
    have hmom := integral_svsPMF_norm_sq_regPinv_subVec_le (paramJacobian v θ) hlam
      (svsPartition_pos_of_lam_pos (paramJacobian v θ) hkm hlam) (paramResidual L v θ)
    have hrb := hr_bound θ
    rw [← hgrad] at hrb
    calc ∫ d, ‖d‖ ^ 2 ∂(dirPMF 0 θ).toMeasure
        ≤ (1 / lam) * ‖paramResidual L v θ‖ ^ 2 := by rw [hint_eq]; exact hmom
      _ ≤ (1 / lam) * (C₁ * ‖gradient (L ∘ v) θ‖ ^ 2 + C₂) :=
          mul_le_mul_of_nonneg_left hrb (one_div_nonneg.mpr hlam.le)
      _ = M * ‖gradient (L ∘ v) θ‖ ^ 2 + M_V := by
          dsimp only [M, M_V]
          ring
  have hmain := bottou_curtis_nocedal_thm_4_10 hcomp_smooth hf_lb hη_pos hη_div hη_sq dirPMF
    hdir_fin hμ_pos hfirst hMV hM hsecond θ₀
  simpa only [sngParamIterPMF_def, sngParamTrajPMF_def, hstep_eq] using hmain

/-! ### 4. Proposition D.2: LLQ Residual Growth Condition -/

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_sq_real x y
  have hcs := abs_real_inner_le_norm x y
  have h1 : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans hcs
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_sub_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul x (-y)

/-- **Proposition D.2**: For any linear least-quadratics problem with
symmetric positive definite Hessian `H ≻ 0`, Jacobian `J ∈ ℝ^{m × n}`, and target `b ∈ ℝ^m`,
there exist constants `C₁, C₂ > 0` such that
`‖H J θ - b‖² ≤ C₁ ‖Jᵀ (H J θ - b)‖² + C₂` for all `θ ∈ ℝ^n`. -/
theorem exists_llqResidual_norm_sq_le_of_posDef {m n : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ θ : EuclideanSpace ℝ (Fin n),
        ‖llqResidual H J b θ‖ ^ 2 ≤
          C₁ * ‖Jᵀ.toEuclideanLin (llqResidual H J b θ)‖ ^ 2 + C₂ := by
  by_cases hJ : J = 0
  · refine ⟨1, ‖b‖ ^ 2 + 1, one_pos, by positivity, fun θ ↦ ?_⟩
    subst hJ
    simp only [llqResidual_def, map_zero, LinearMap.zero_apply, zero_sub, norm_neg,
      Matrix.transpose_zero, norm_zero, sq, mul_zero, zero_add]
    linarith
  · have hm_pos : 0 < m :=
      Nat.pos_of_ne_zero fun hm0 ↦ hJ (by subst hm0; ext i; exact Fin.elim0 i)
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    let D := canonicalRankCompactSVD J
    have hD : IsRankCompactSVD D J := isRankCompactSVD_canonicalRankCompactSVD J
    have hr_pos : 0 < J.rank := by
      refine Nat.pos_of_ne_zero fun hr0 ↦ hJ ?_
      rw [hD.eq_eval]
      ext i j
      rw [Matrix.CompactSVD.eval_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ absurd k.2 (by omega)
    let idx_last : Fin J.rank := ⟨J.rank - 1, Nat.sub_lt hr_pos Nat.one_pos⟩
    let s_min : ℝ := D.s idx_last
    have hs_min_pos : 0 < s_min := hD.s_pos idx_last
    have hs_min_le : ∀ i : Fin J.rank, s_min ≤ D.s i := fun i ↦
      hD.antitone_s (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))
    let lam_min : ℝ := hH.isHermitian.minEigenvalue
    have hlam_min_pos : 0 < lam_min := hH.minEigenvalue_pos
    have hJeq : J = D.U * Matrix.diagonal D.s * D.Vᵀ := hD.eq_eval.trans D.eval_def
    have hUUtJ : D.U * D.Uᵀ * J = J := by
      calc D.U * D.Uᵀ * J
          = D.U * D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ) := congrArg (D.U * D.Uᵀ * ·) hJeq
        _ = D.U * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by simp only [Matrix.mul_assoc]
        _ = D.U * Matrix.diagonal D.s * D.Vᵀ := by rw [hD.U_transpose_mul_U, Matrix.mul_one]
        _ = J := hJeq.symm
    have hJT_eq : Jᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
      calc Jᵀ
          = (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ := congrArg Matrix.transpose hJeq
        _ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hUUt_v : ∀ θ, D.U.toEuclideanLin (D.Uᵀ.toEuclideanLin (J.toEuclideanLin θ)) =
        J.toEuclideanLin θ := by
      intro θ
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hUUtJ]
    have hnorm_Ut : ∀ θ, ‖D.Uᵀ.toEuclideanLin (J.toEuclideanLin θ)‖ = ‖J.toEuclideanLin θ‖ := by
      intro θ
      have hsq : ‖D.Uᵀ.toEuclideanLin (J.toEuclideanLin θ)‖ ^ 2 = ‖J.toEuclideanLin θ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_toEuclideanLin_transpose_left, hUUt_v θ]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hs_mul_le : ∀ w : EuclideanSpace ℝ (Fin m),
        s_min * ‖D.Uᵀ.toEuclideanLin w‖ ≤ ‖Jᵀ.toEuclideanLin w‖ := by
      intro w
      let u : EuclideanSpace ℝ (Fin J.rank) := (Matrix.diagonal D.s * D.Uᵀ).toEuclideanLin w
      have hV_iso : ‖Jᵀ.toEuclideanLin w‖ ^ 2 = ‖u‖ ^ 2 := by
        have hJTw : Jᵀ.toEuclideanLin w = D.V.toEuclideanLin u := by
          dsimp only [u]
          rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc, ← hJT_eq]
        rw [hJTw, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← inner_toEuclideanLin_transpose_left, ← LinearMap.comp_apply,
          ← Matrix.toLpLin_mul_same, hD.V_transpose_mul_V, Matrix.toLpLin_one,
          LinearMap.id_apply]
      have hu_sq : s_min ^ 2 * ‖D.Uᵀ.toEuclideanLin w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hui : u.ofLp i = D.s i * (D.Uᵀ.toEuclideanLin w).ofLp i := by
          change ((Matrix.diagonal D.s * D.Uᵀ) *ᵥ w.ofLp) i = _
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
          rfl
        rw [hui, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hs_min_pos.le (hs_min_le i) 2) (sq_nonneg _)
      have hsq_le : (s_min * ‖D.Uᵀ.toEuclideanLin w‖) ^ 2 ≤ ‖Jᵀ.toEuclideanLin w‖ ^ 2 := by
        rw [mul_pow, hV_iso]
        exact hu_sq
      nlinarith [mul_nonneg hs_min_pos.le (norm_nonneg (D.Uᵀ.toEuclideanLin w)),
        norm_nonneg (Jᵀ.toEuclideanLin w)]
    have hden_pos : 0 < s_min * lam_min := mul_pos hs_min_pos hlam_min_pos
    let K : ℝ := ‖H‖ / (s_min * lam_min)
    have hK_nn : 0 ≤ K := div_nonneg (norm_nonneg H) hden_pos.le
    let C₁ : ℝ := 4 * K ^ 2 + 1
    let C₂ : ℝ := 4 * K ^ 2 * ‖Jᵀ.toEuclideanLin b‖ ^ 2 + 2 * ‖b‖ ^ 2 + 1
    refine ⟨C₁, C₂, by positivity, by positivity, fun θ ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin m) := J.toEuclideanLin θ
    have hray : lam_min * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ := by
      simpa only [RCLike.re_to_real] using hH.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
    have hinner_le :
        ⟪v, H.toEuclideanLin v⟫_ℝ ≤ ‖v‖ * ‖D.Uᵀ.toEuclideanLin (H.toEuclideanLin v)‖ := by
      calc ⟪v, H.toEuclideanLin v⟫_ℝ
          = ⟪D.U.toEuclideanLin (D.Uᵀ.toEuclideanLin v), H.toEuclideanLin v⟫_ℝ := by
            rw [hUUt_v θ]
        _ = ⟪D.Uᵀ.toEuclideanLin v, D.Uᵀ.toEuclideanLin (H.toEuclideanLin v)⟫_ℝ := by
            rw [real_inner_comm, ← inner_toEuclideanLin_transpose_left, real_inner_comm]
        _ ≤ ‖D.Uᵀ.toEuclideanLin v‖ * ‖D.Uᵀ.toEuclideanLin (H.toEuclideanLin v)‖ :=
            real_inner_le_norm _ _
        _ = ‖v‖ * ‖D.Uᵀ.toEuclideanLin (H.toEuclideanLin v)‖ := by rw [hnorm_Ut θ]
    have hv_bound : s_min * lam_min * ‖v‖ ≤ ‖Jᵀ.toEuclideanLin (H.toEuclideanLin v)‖ := by
      rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
      · rw [← hv0, mul_zero]
        exact norm_nonneg _
      · have hprod_le :
            s_min * lam_min * ‖v‖ ^ 2 ≤ ‖v‖ * ‖Jᵀ.toEuclideanLin (H.toEuclideanLin v)‖ := by
          calc s_min * lam_min * ‖v‖ ^ 2
              = s_min * (lam_min * ‖v‖ ^ 2) := by ring
            _ ≤ s_min * (‖v‖ * ‖D.Uᵀ.toEuclideanLin (H.toEuclideanLin v)‖) :=
                mul_le_mul_of_nonneg_left (hray.trans hinner_le) hs_min_pos.le
            _ = ‖v‖ * (s_min * ‖D.Uᵀ.toEuclideanLin (H.toEuclideanLin v)‖) := by ring
            _ ≤ ‖v‖ * ‖Jᵀ.toEuclideanLin (H.toEuclideanLin v)‖ :=
                mul_le_mul_of_nonneg_left (hs_mul_le (H.toEuclideanLin v)) (norm_nonneg v)
        nlinarith
    have hHv_le : ‖H.toEuclideanLin v‖ ≤ K * ‖Jᵀ.toEuclideanLin (H.toEuclideanLin v)‖ := by
      have hop : ‖H.toEuclideanLin v‖ ≤ ‖H‖ * ‖v‖ := by
        rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) H]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) H).le_opNorm v
      have hv_div : ‖v‖ ≤ ‖Jᵀ.toEuclideanLin (H.toEuclideanLin v)‖ / (s_min * lam_min) :=
        (le_div_iff₀ hden_pos).mpr (by linarith)
      calc ‖H.toEuclideanLin v‖
          ≤ ‖H‖ * ‖v‖ := hop
        _ ≤ ‖H‖ * (‖Jᵀ.toEuclideanLin (H.toEuclideanLin v)‖ / (s_min * lam_min)) :=
            mul_le_mul_of_nonneg_left hv_div (norm_nonneg H)
        _ = K * ‖Jᵀ.toEuclideanLin (H.toEuclideanLin v)‖ := by dsimp only [K]; ring
    have hHv_sq :
        ‖H.toEuclideanLin v‖ ^ 2 ≤ K ^ 2 * ‖Jᵀ.toEuclideanLin (H.toEuclideanLin v)‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hHv_le 2
      rwa [mul_pow] at this
    have hres_sq : ‖llqResidual H J b θ‖ ^ 2 ≤ 2 * ‖H.toEuclideanLin v‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      rw [llqResidual_def]
      exact norm_sub_sq_le_two_mul (H.toEuclideanLin v) b
    have hJT_Hv_sq :
        ‖Jᵀ.toEuclideanLin (H.toEuclideanLin v)‖ ^ 2 ≤
          2 * ‖Jᵀ.toEuclideanLin (llqResidual H J b θ)‖ ^ 2 + 2 * ‖Jᵀ.toEuclideanLin b‖ ^ 2 := by
      have hdecomp : H.toEuclideanLin v = llqResidual H J b θ + b := by
        rw [llqResidual_def, sub_add_cancel]
      rw [hdecomp, map_add]
      exact norm_add_sq_le_two_mul _ _
    have hcomb :
        2 * ‖H.toEuclideanLin v‖ ^ 2 ≤
          4 * K ^ 2 * ‖Jᵀ.toEuclideanLin (llqResidual H J b θ)‖ ^ 2 +
            4 * K ^ 2 * ‖Jᵀ.toEuclideanLin b‖ ^ 2 := by
      nlinarith [sq_nonneg K]
    dsimp only [C₁, C₂]
    nlinarith [sq_nonneg ‖Jᵀ.toEuclideanLin (llqResidual H J b θ)‖]

/-! ### 5. Non-Vacuity Witness -/

/-- Concrete `Fin 2` non-vacuity witness instantiating `svs_sng_global_convergence` on the
quadratic objective `L(v) = (1 / 2) ‖v‖²`, identity model `v(θ) = θ`, mini-batch size `k = 1`,
regularization `λ = 1`, and harmonic step sizes `η_t = 1 / (t + 1)`. -/
theorem sng_global_convergence_fin_two_witness (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let J : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := llqLoss H 0
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := J.toEuclideanLin
    let η : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
    let μ : EuclideanSpace ℝ (Fin 2) → PMF (RowBatch 2 1) := fun θ ↦
      svsPMF (paramJacobian v θ) 1 1 (by norm_num)
        (svsPartition_pos_of_lam_pos (paramJacobian v θ) (by omega) (by norm_num))
    Summable (fun t ↦ η t *
        ∫ θ, ‖gradient (L ∘ v) θ‖ ^ 2 ∂(sngParamIterPMF L v 1 η μ θ₀ t).toMeasure) ∧
      Filter.Tendsto
        (fun T : ℕ ↦
          ∫ traj,
            (∑ t : Fin (T + 1), η t.1)⁻¹ *
              ∑ t : Fin (T + 1), η t.1 * ‖gradient (L ∘ v) (traj t)‖ ^ 2
          ∂(sngParamTrajPMF L v 1 η μ θ₀ T).toMeasure)
        Filter.atTop (nhds 0) := by
  intro H J L v η μ
  have hv_eq : v = id := funext fun x ↦ by
    dsimp only [v, J]
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
    rfl
  have hL_eq : L = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2 := funext fun x ↦ by
    dsimp only [L, H]
    rw [llqLoss_def, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      inner_zero_right, sub_zero]
    ring
  have hcomp_eq : L ∘ v = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2 := by
    rw [hv_eq, Function.comp_id, hL_eq]
  have hv_diff : Differentiable ℝ v := by
    rw [hv_eq]
    exact differentiable_id
  have hL_diff : Differentiable ℝ L := fun x ↦
    (hasFDerivAt_llqLoss Matrix.isHermitian_one 0 x).differentiableAt
  have hv_lip : LipschitzWith 1 v := by
    rw [hv_eq]
    exact LipschitzWith.id
  have hgrad_comp : gradient (L ∘ v) = id := funext fun θ ↦ by
    rw [gradient_comp_eq_transpose_paramJacobian (hv_diff θ) (hL_diff (v θ))]
    dsimp only [v, L, J, H]
    rw [paramJacobian_toEuclideanLin, paramResidual_llqLoss Matrix.isHermitian_one,
      llqResidual_def, Matrix.transpose_one, Matrix.toLpLin_one, LinearMap.id_apply, sub_zero]
    rfl
  have hcomp_smooth : TauCeti.HasLipschitzGrad 1 (L ∘ v) (gradient (L ∘ v)) := by
    rw [hgrad_comp, hcomp_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_lb : ∀ θ, (0 : ℝ) ≤ L (v θ) := fun θ ↦ by
    change 0 ≤ (L ∘ v) θ
    rw [hcomp_eq]
    positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, hllq⟩ :=
    exists_llqResidual_norm_sq_le_of_posDef (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) J 0
  have hr_bound : ∀ θ,
      ‖paramResidual L v θ‖ ^ 2 ≤
        C₁ * ‖(paramJacobian v θ)ᵀ.toEuclideanLin (paramResidual L v θ)‖ ^ 2 + C₂ := by
    intro θ
    dsimp only [v, L, H]
    rw [paramJacobian_toEuclideanLin, paramResidual_llqLoss Matrix.isHermitian_one]
    exact hllq θ
  have hη_pos : ∀ t, 0 < η t := fun t ↦ by dsimp only [η]; positivity
  have hη_div :
      Filter.Tendsto (fun T ↦ ∑ t ∈ Finset.range (T + 1), η t) Filter.atTop Filter.atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hη_sq : Summable (fun t ↦ η t ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable (fun t : ℕ ↦ (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hp
    refine hshift.congr fun t ↦ ?_
    dsimp only [η]
    rw [one_div, one_div, inv_pow]
    push_cast
    rfl
  exact svs_sng_global_convergence (hk1 := le_rfl) (hkm := by omega) (hlam := zero_lt_one)
    hv_diff hL_diff hv_lip hcomp_smooth hf_lb hC₁ hC₂ hr_bound hη_pos hη_div hη_sq θ₀

end Papers.arxiv_2508_21022
end
