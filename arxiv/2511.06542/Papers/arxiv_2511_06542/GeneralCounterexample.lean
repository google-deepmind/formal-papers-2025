module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaegeun Song, Zhong Zheng, Bing Li,
   Lingzhou Xue, "Collapsing Categories for Regression with Mixed Predictors", arXiv:2511.06542
   (v1), https://arxiv.org/abs/2511.06542. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06542.ConsistencyGeneral
public import Papers.arxiv_2511_06542.LinearIrrepresentable

/-!
# Counterexample to Unweighted Projection/Irrepresentability in Nonlinear Regression

Constructs an explicit noiseless heteroskedastic Gaussian GLM instance (`m = 4`, `p = 1`, `s = 3`,
`sizes = ![2, 1, 1]`, `X = I_4`, weights `h = ![1, 4, 1, 1]`, true group coefficients
`γ₀ = (4, 2, 0)`, `β₀ = (4, 4, 2, 0)`, `Y = X β₀`) showing that the unweighted orthogonal
projection `Q_{XA}` and unweighted Assumption 1 (`irrepVector`, printed in Theorem 3.1,
Section 3.1) do **not** suffice for category collapsing consistency:
1. Unweighted Assumption 1 holds trivially (`irrepVector X sizes γ₀ = 0`).
2. The Hessian-weighted irrepresentable condition fails (`P_H v₀ - v₀ ∉ sameGroupSubdiffSum sizes`).
3. For every tuning parameter `lam ∈ (0, 1 / 4)`, no global minimizer `βHat` of the GPVF-LASSO
   objective collapses categories `0` and `1` (`βHat 0 ≠ βHat 1`).

## Main declarations

- `heteroskedasticGaussianLoss`, `heteroskedasticGaussianLoss_def`: heteroskedastic Gaussian GLM
  negative log-likelihood `(1 / 2) ∑_u ∑_i h_{ui} (Y_{ui} - η_{ui})²`.
- `theorem_nonlinear_unweighted_irrep_counterexample`: full counterexample showing unweighted
  Assumption 1 holds while Hessian-weighted irrepresentability and category collapsing fail for all
  `lam ∈ (0, 1 / 4)`.
- `theorem_nonlinear_unweighted_irrep_asymptotic_counterexample`: asymptotic counterexample with
  `n_{N,u} = (N + 1)^4` and `λ_N = (N + 1)^3` satisfying all six stated Theorem 3.1 conditions while
  failing category collapsing for all `N ≥ 4`.

## Source correspondence

Counterexample to the unweighted conditions in Theorem 3.1 (Section 3.1 of
`Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`).
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius NNReal Pointwise

namespace Papers.arxiv_2511_06542

section HeteroskedasticCounterexample

/-- Heteroskedastic Gaussian negative log-likelihood loss
`ρ(Y, η) = (1 / 2) ∑_{u=1}^m ∑_{i=1}^{n_u} h_{ui} (Y_{ui} - η_{ui})²`. -/
noncomputable def heteroskedasticGaussianLoss {m : ℕ} {n : Fin m → ℕ}
    (h : ∀ u : Fin m, Fin (n u) → ℝ) (Y η : RespVec n) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin m, ∑ i : Fin (n u), h u i * (Y u i - η u i) ^ 2

/-- Definitional unfolding of `heteroskedasticGaussianLoss`. -/
theorem heteroskedasticGaussianLoss_def {m : ℕ} {n : Fin m → ℕ}
    (h : ∀ u : Fin m, Fin (n u) → ℝ) (Y η : RespVec n) :
    heteroskedasticGaussianLoss h Y η =
      (1 / 2 : ℝ) * ∑ u : Fin m, ∑ i : Fin (n u), h u i * (Y u i - η u i) ^ 2 := by rfl

private noncomputable def cxVec (a b c d : ℝ) : BlockVec 4 1 :=
  WithLp.toLp 2 ![EuclideanSpace.single 0 a, EuclideanSpace.single 0 b,
    EuclideanSpace.single 0 c, EuclideanSpace.single 0 d]

private noncomputable def cxSizes : Fin 3 → ℕ := ![2, 1, 1]

private noncomputable def cxDesign : ∀ _ : Fin 4, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

private noncomputable def cxWeights : ∀ _ : Fin 4, Fin 1 → ℝ :=
  ![fun _ ↦ 1, fun _ ↦ 4, fun _ ↦ 1, fun _ ↦ 1]

private noncomputable def cxHessOp :
    RespVec (fun _ : Fin 4 ↦ 1) →ₗ[ℝ] RespVec (fun _ : Fin 4 ↦ 1) where
  toFun v := WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun i ↦ cxWeights u i * v u i
  map_add' _ _ := by ext a i; simp [mul_add]
  map_smul' _ _ := by ext a i; simp; ring

private noncomputable def cxGamma0 : BlockVec 3 1 :=
  WithLp.toLp 2 ![EuclideanSpace.single 0 4, EuclideanSpace.single 0 2, EuclideanSpace.single 0 0]

private lemma cx_part : IsContiguousPartition (m := 4) 1 cxSizes := by
  rw [isContiguousPartition_def]
  exact ⟨fun u ↦ by fin_cases u <;> decide, by decide, by decide, fun u ↦ by fin_cases u <;> decide⟩

private lemma cx_collapse_apply (γ : BlockVec 3 1) :
    collapseOp (m := 4) cxSizes γ = cxVec (γ 0 0) (γ 0 0) (γ 1 0) (γ 2 0) := by
  ext u i
  fin_cases i
  have h0 : groupIdx cxSizes cx_part.sum_eq 0 = 0 := by
    rw [← mem_groupMembers_iff_groupIdx_eq cxSizes cx_part.sum_eq, mem_groupMembers]; decide
  have h1 : groupIdx cxSizes cx_part.sum_eq 1 = 0 := by
    rw [← mem_groupMembers_iff_groupIdx_eq cxSizes cx_part.sum_eq, mem_groupMembers]; decide
  have h2 : groupIdx cxSizes cx_part.sum_eq 2 = 1 := by
    rw [← mem_groupMembers_iff_groupIdx_eq cxSizes cx_part.sum_eq, mem_groupMembers]; decide
  have h3 : groupIdx cxSizes cx_part.sum_eq 3 = 2 := by
    rw [← mem_groupMembers_iff_groupIdx_eq cxSizes cx_part.sum_eq, mem_groupMembers]; decide
  fin_cases u <;>
    simp [collapseOp_apply cxSizes cx_part.sum_eq, h0, h1, h2, h3, cxVec]

private lemma cx_betweenSubgrad :
    betweenSubgrad (m := 4) cxSizes cxGamma0 = cxVec 2 2 (-1) (-3) := by
  rw [betweenSubgrad_def, cx_collapse_apply]
  have hact : activePairs (m := 4) cxSizes = {(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    decide
  have hnorm_pos : ∀ c : ℝ, 0 < c →
      ‖EuclideanSpace.single (0 : Fin 1) c‖⁻¹ * c = 1 := by
    intro c hc
    rw [PiLp.norm_single, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hc.ne']
  rw [hact]
  simp only [Finset.sum_insert (by decide : (0, 2) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (1, 2) ∉ ({(1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (1, 3) ∉ ({(2, 3)} : Finset (Fin 4 × Fin 4))),
    Finset.sum_singleton]
  ext u i
  fin_cases i
  fin_cases u <;>
    simp [cxVec, cxGamma0, ← PiLp.single_sub, blockEmbed_apply_self,
      blockEmbed_apply_of_ne] <;>
    norm_num

private lemma cx_unweighted_irrep :
    irrepVector cxDesign cxSizes cxGamma0 = 0 ∧
      irrepVector cxDesign cxSizes cxGamma0 ∈ (1 - (1 / 2 : ℝ)) • sameGroupSubdiffSum cxSizes := by
  have hgram_id : ∀ z : BlockVec 4 1, gramOp cxDesign z = z := by
    intro z
    rw [gramOp_def]
    ext u i
    fin_cases i; fin_cases u <;> simp [cxDesign, Matrix.toEuclideanLin]
  let γ_v : BlockVec 3 1 := WithLp.toLp 2
    ![EuclideanSpace.single 0 2, EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 (-3)]
  have hA_v : collapseOp (m := 4) cxSizes γ_v = betweenSubgrad (m := 4) cxSizes cxGamma0 := by
    rw [cx_betweenSubgrad, cx_collapse_apply]
    simp [γ_v]
  have hred_apply : reducedGramOp cxDesign cxSizes γ_v =
      (collapseOp (m := 4) cxSizes).adjoint (betweenSubgrad (m := 4) cxSizes cxGamma0) := by
    rw [← hA_v, reducedGramOp_def, LinearMap.comp_apply, LinearMap.comp_apply, hgram_id]
  have hinv : linMapInv (reducedGramOp cxDesign cxSizes)
      ((collapseOp (m := 4) cxSizes).adjoint (betweenSubgrad (m := 4) cxSizes cxGamma0)) = γ_v := by
    have hbij := bijective_reducedGramOp (m := 4) (s := 3) (p := 1)
      (n := fun _ ↦ 1) cx_part.pos cx_part.sum_eq
      (fun u v₁ v₂ hv ↦ by
        ext i; fin_cases i
        have h0 := congrFun hv ⟨0, by decide⟩
        change (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec v₁ ⟨0, by decide⟩ =
          (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec v₂ ⟨0, by decide⟩ at h0
        simpa only [Matrix.one_mulVec] using h0)
    rw [← hred_apply]
    exact linMapInv_apply_apply hbij γ_v
  have hzero : irrepVector cxDesign cxSizes cxGamma0 = 0 := by
    rw [irrepVector_def, irrepProj_def, hinv, hgram_id, hA_v, sub_self]
  exact ⟨hzero, by rw [hzero]; exact ⟨0, zero_mem_sameGroupSubdiffSum cxSizes, smul_zero _⟩⟩

private lemma cx_weighted_irrep_fails :
    hessianProjOp cxSizes cxDesign cxHessOp (betweenSubgrad (m := 4) cxSizes cxGamma0) -
      betweenSubgrad (m := 4) cxSizes cxGamma0 ∉ sameGroupSubdiffSum cxSizes := by
  intro hmem
  let M : BlockVec 3 1 →ₗ[ℝ] BlockVec 3 1 :=
    (collapseOp (m := 4) cxSizes).adjoint ∘ₗ (blockDesignOp cxDesign).adjoint ∘ₗ cxHessOp ∘ₗ
      blockDesignOp cxDesign ∘ₗ collapseOp cxSizes
  let γ_H : BlockVec 3 1 := WithLp.toLp 2
    ![EuclideanSpace.single 0 (4 / 5), EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 (-3)]
  have hM_val : M γ_H =
      (collapseOp (m := 4) cxSizes).adjoint (betweenSubgrad (m := 4) cxSizes cxGamma0) := by
    rw [cx_betweenSubgrad]
    ext u i
    fin_cases i
    have hgm0 : groupMembers (m := 4) cxSizes 0 = {0, 1} := by decide
    have hgm1 : groupMembers (m := 4) cxSizes 1 = {2} := by decide
    have hgm2 : groupMembers (m := 4) cxSizes 2 = {3} := by decide
    fin_cases u <;>
      simp [M, cxHessOp, cxDesign, cxWeights, γ_H, cxVec, adjoint_collapseOp_apply,
        hgm0, hgm1, hgm2, cx_collapse_apply, Matrix.toEuclideanLin]
    norm_num
  have hM_unit : IsUnit M := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro γ hγ
    rw [LinearMap.mem_ker] at hγ
    have hinner : ⟪γ, M γ⟫_ℝ = 0 := by rw [hγ, inner_zero_right]
    have hquad : 5 * (γ 0 0) ^ 2 + (γ 1 0) ^ 2 + (γ 2 0) ^ 2 = 0 := by
      rw [← hinner]
      simp only [M, LinearMap.comp_apply, LinearMap.adjoint_inner_right, PiLp.inner_apply,
        Fin.sum_univ_four, cxHessOp, LinearMap.coe_mk, AddHom.coe_mk, cxWeights,
        cx_collapse_apply, cxVec, Fin.sum_univ_one, blockDesignOp_apply, cxDesign,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        RCLike.inner_apply, conj_trivial, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, PiLp.single_apply, ↓reduceIte]
      ring
    have hg0 : γ 0 0 = 0 := by nlinarith [sq_nonneg (γ 0 0), sq_nonneg (γ 1 0), sq_nonneg (γ 2 0)]
    have hg1 : γ 1 0 = 0 := by nlinarith [sq_nonneg (γ 0 0), sq_nonneg (γ 1 0), sq_nonneg (γ 2 0)]
    have hg2 : γ 2 0 = 0 := by nlinarith [sq_nonneg (γ 0 0), sq_nonneg (γ 1 0), sq_nonneg (γ 2 0)]
    ext u i
    fin_cases i; fin_cases u <;> simp [hg0, hg1, hg2]
  have hinv_H : Ring.inverse M
      ((collapseOp (m := 4) cxSizes).adjoint (betweenSubgrad (m := 4) cxSizes cxGamma0)) = γ_H := by
    rw [← hM_val]
    change (Ring.inverse M * M) γ_H = γ_H
    rw [Ring.inverse_mul_cancel M hM_unit, one_apply_eq_self]
  have hPH_val : hessianProjOp cxSizes cxDesign cxHessOp
      (betweenSubgrad (m := 4) cxSizes cxGamma0) =
      cxVec (4 / 5) (16 / 5) (-1) (-3) := by
    rw [hessianProjOp_apply]
    change (blockDesignOp cxDesign).adjoint (cxHessOp (blockDesignOp cxDesign
      (collapseOp (m := 4) cxSizes (Ring.inverse M ((collapseOp (m := 4) cxSizes).adjoint
        (betweenSubgrad (m := 4) cxSizes cxGamma0)))))) = _
    rw [hinv_H]
    ext u i
    fin_cases i
    fin_cases u <;>
      (simp only [cxHessOp, LinearMap.coe_mk, AddHom.coe_mk, cxWeights, γ_H, cxVec,
        cx_collapse_apply, adjoint_blockDesignOp_apply, blockDesignOp_apply, cxDesign,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
       norm_num)
  rw [hPH_val, cx_betweenSubgrad, mem_sameGroupSubdiffSum_iff] at hmem
  obtain ⟨α, hα_le, hα_sum⟩ := hmem
  have hinact : inactivePairs (m := 4) cxSizes = {(0, 1)} := by decide
  rw [hinact, Finset.sum_singleton] at hα_sum
  have hcoord0 := congrArg (fun z : BlockVec 4 1 ↦ z 0 0) hα_sum
  simp only [cxVec, PiLp.sub_apply, Matrix.cons_val_zero, blockEmbed_apply_self,
    blockEmbed_apply_of_ne (by decide : (0 : Fin 4) ≠ 1), sub_zero,
    PiLp.single_apply, ↓reduceIte] at hcoord0
  have hnorm01 : |α (0, 1) 0| ≤ 1 := by
    have h1 : |α (0, 1) 0| ≤ ‖α (0, 1)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (α (0, 1)) 0
    exact h1.trans (hα_le (0, 1) (by decide))
  rw [hcoord0] at hnorm01
  norm_num at hnorm01

private lemma pairPenalty_cxVec (lam a b c d : ℝ) :
    pairPenalty (fun _ _ ↦ lam) (cxVec a b c d) =
      lam * (|a - b| + |a - c| + |a - d| + |b - c| + |b - d| + |c - d|) := by
  rw [pairPenalty_def]
  have hord : orderedPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hnorm : ∀ x y : ℝ,
      ‖EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) y‖ = |x - y| := by
    intro x y
    rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
  rw [hord]
  simp only [Finset.sum_insert (by decide : (0, 1) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (0, 2) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (1, 2) ∉ ({(1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))),
    Finset.sum_insert (by decide : (1, 3) ∉ ({(2, 3)} : Finset (Fin 4 × Fin 4))),
    Finset.sum_singleton, pairNorm_apply, cxVec, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hnorm]
  ring

private noncomputable def cxObj (lam a b c d : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - b) ^ 2 + (2 - c) ^ 2 + (0 - d) ^ 2) +
    lam * (|a - b| + |a - c| + |a - d| + |b - c| + |b - d| + |c - d|)

private lemma cxObj_eq (lam a b c d : ℝ) :
    gpvfObj (heteroskedasticGaussianLoss cxWeights) cxDesign
      (blockDesignOp cxDesign (collapseOp cxSizes cxGamma0)) (fun _ _ ↦ lam) (cxVec a b c d) =
      cxObj lam a b c d := by
  rw [gpvfObj_def, heteroskedasticGaussianLoss_def, pairPenalty_cxVec, cxObj]
  congr 1
  rw [Fin.sum_univ_four]
  simp [cxWeights, cxDesign, cxGamma0, cx_collapse_apply, cxVec, Matrix.toEuclideanLin]

private lemma eq_cxVec (z : BlockVec 4 1) :
    z = cxVec (z 0 0) (z 1 0) (z 2 0) (z 3 0) := by
  ext u i
  fin_cases i
  fin_cases u <;> simp [cxVec]

private lemma cx_bound_a_lo {lam a b c : ℝ} (hlam0 : 0 < lam)
    (hmin : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z) :
    4 - (3 / 4 : ℝ) * lam ≤ a := by
  by_contra hlt
  push Not at hlt
  let δ : ℝ := -(4 * (a - 4) + 3 * lam) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hle := hmin a (a + δ) b c
  dsimp [cxObj] at hle
  have ht1 : |a - (a + δ)| = δ := by rw [show a - (a + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
  have ht2 : |(a + δ) - b| ≤ |a - b| + δ := by
    have := abs_add_le (a - b) δ; rw [abs_of_pos hδ] at this
    rwa [show a - b + δ = (a + δ) - b by ring] at this
  have ht3 : |(a + δ) - c| ≤ |a - c| + δ := by
    have := abs_add_le (a - c) δ; rw [abs_of_pos hδ] at this
    rwa [show a - c + δ = (a + δ) - c by ring] at this
  have hpen_le : lam * (|a - (a + δ)| + |a - b| + |a - c| + |(a + δ) - b| +
      |(a + δ) - c| + |b - c|) ≤
      lam * (|a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c|) + 3 * lam * δ := by
    have : |a - (a + δ)| + |a - b| + |a - c| + |(a + δ) - b| + |(a + δ) - c| + |b - c| ≤
        |a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c| + 3 * δ := by
      simp only [sub_self, abs_zero]; linarith
    nlinarith
  have hquad_diff :
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - (a + δ)) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) -
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
      4 * (a - 4) * δ + 2 * δ ^ 2 := by ring
  have hneg : (4 * (a - 4) + 3 * lam) * δ + 2 * δ ^ 2 < 0 := by dsimp [δ]; nlinarith
  linarith

private lemma cx_bound_b {lam a b c : ℝ} (hlam0 : 0 < lam)
    (hmin : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z) :
    2 - 3 * lam ≤ b ∧ b ≤ 2 + 3 * lam := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    let δ : ℝ := -(b - 2 + 3 * lam)
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hle := hmin a a (b + δ) c
    dsimp [cxObj] at hle
    have ht1 : |a - (b + δ)| ≤ |a - b| + δ := by
      have := abs_add_le (a - b) (-δ); rw [abs_neg, abs_of_pos hδ] at this
      rwa [show a - b + -δ = a - (b + δ) by ring] at this
    have ht2 : |(b + δ) - c| ≤ |b - c| + δ := by
      have := abs_add_le (b - c) δ; rw [abs_of_pos hδ] at this
      rwa [show b - c + δ = (b + δ) - c by ring] at this
    have hpen_le : lam * (|a - a| + |a - (b + δ)| + |a - c| + |a - (b + δ)| +
        |a - c| + |(b + δ) - c|) ≤
        lam * (|a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c|) + 3 * lam * δ := by
      nlinarith
    have hquad_diff :
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - (b + δ)) ^ 2 + (0 - c) ^ 2) -
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
        (b - 2) * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
    have hneg : (b - 2 + 3 * lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by dsimp [δ]; nlinarith
    linarith
  · by_contra hgt
    push Not at hgt
    let δ : ℝ := b - 2 - 3 * lam
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hle := hmin a a (b - δ) c
    dsimp [cxObj] at hle
    have ht1 : |a - (b - δ)| ≤ |a - b| + δ := by
      have := abs_add_le (a - b) δ; rw [abs_of_pos hδ] at this
      rwa [show a - b + δ = a - (b - δ) by ring] at this
    have ht2 : |(b - δ) - c| ≤ |b - c| + δ := by
      have := abs_add_le (b - c) (-δ); rw [abs_neg, abs_of_pos hδ] at this
      rwa [show b - c + -δ = (b - δ) - c by ring] at this
    have hpen_le : lam * (|a - a| + |a - (b - δ)| + |a - c| + |a - (b - δ)| +
        |a - c| + |(b - δ) - c|) ≤
        lam * (|a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c|) + 3 * lam * δ := by
      nlinarith
    have hquad_diff :
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - (b - δ)) ^ 2 + (0 - c) ^ 2) -
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
        -(b - 2) * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
    have hneg : (-(b - 2) + 3 * lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by dsimp [δ]; nlinarith
    linarith

private lemma cx_bound_c_hi {lam a b c : ℝ} (hlam0 : 0 < lam)
    (hmin : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z) :
    c ≤ 3 * lam := by
  by_contra hgt
  push Not at hgt
  let δ : ℝ := c - 3 * lam
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hle := hmin a a b (c - δ)
  dsimp [cxObj] at hle
  have ht1 : |a - (c - δ)| ≤ |a - c| + δ := by
    have := abs_add_le (a - c) δ; rw [abs_of_pos hδ] at this
    rwa [show a - c + δ = a - (c - δ) by ring] at this
  have ht2 : |b - (c - δ)| ≤ |b - c| + δ := by
    have := abs_add_le (b - c) δ; rw [abs_of_pos hδ] at this
    rwa [show b - c + δ = b - (c - δ) by ring] at this
  have hpen_le : lam * (|a - a| + |a - b| + |a - (c - δ)| + |a - b| +
      |a - (c - δ)| + |b - (c - δ)|) ≤
      lam * (|a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c|) + 3 * lam * δ := by
    nlinarith
  have hquad_diff :
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - (c - δ)) ^ 2) -
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
      -c * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
  have hneg : (-c + 3 * lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by dsimp [δ]; nlinarith
  linarith

private lemma cx_sharp_bc {lam a b c : ℝ} (hcb : c < b) (hba : b < a)
    (hmin : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z) :
    3 * lam ≤ c ∧ 2 + lam ≤ b := by
  have hc_sharp : 3 * lam ≤ c := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := min ((b - c) / 2) (3 * lam - c)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_bc : c + δ ≤ b := by
      have := min_le_left ((b - c) / 2) (3 * lam - c); dsimp [δ] at *; linarith
    have hδ_ac : c + δ ≤ a := by linarith
    have hle := hmin a a b (c + δ)
    dsimp [cxObj] at hle
    rw [abs_of_nonneg (by linarith : 0 ≤ a - c), abs_of_nonneg (by linarith : 0 ≤ b - c),
      abs_of_nonneg (by linarith : 0 ≤ a - (c + δ)),
      abs_of_nonneg (by linarith : 0 ≤ b - (c + δ))] at hle
    have hquad_diff :
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - (c + δ)) ^ 2) -
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
        c * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
    have hpen_diff : lam * (|a - a| + |a - b| + (a - (c + δ)) + |a - b| +
        (a - (c + δ)) + (b - (c + δ))) -
        lam * (|a - a| + |a - b| + (a - c) + |a - b| + (a - c) + (b - c)) = -3 * lam * δ := by ring
    have hδ_le : δ ≤ 3 * lam - c := min_le_right _ _
    have hneg : (c - 3 * lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by nlinarith
    linarith
  have hb_sharp : 2 + lam ≤ b := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := min ((a - b) / 2) (2 + lam - b)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_ab : b + δ ≤ a := by
      have := min_le_left ((a - b) / 2) (2 + lam - b); dsimp [δ] at *; linarith
    have hle := hmin a a (b + δ) c
    dsimp [cxObj] at hle
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b), abs_of_nonneg (by linarith : 0 ≤ b - c),
      abs_of_nonneg (by linarith : 0 ≤ a - (b + δ)),
      abs_of_nonneg (by linarith : 0 ≤ (b + δ) - c)] at hle
    have hquad_diff :
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - (b + δ)) ^ 2 + (0 - c) ^ 2) -
        (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
        (b - 2) * δ + (1 / 2 : ℝ) * δ ^ 2 := by ring
    have hpen_diff : lam * (|a - a| + (a - (b + δ)) + |a - c| + (a - (b + δ)) +
        |a - c| + ((b + δ) - c)) -
        lam * (|a - a| + (a - b) + |a - c| + (a - b) + |a - c| + (b - c)) = -lam * δ := by ring
    have hδ_le : δ ≤ 2 + lam - b := min_le_right _ _
    have hneg : (b - 2 - lam) * δ + (1 / 2 : ℝ) * δ ^ 2 < 0 := by nlinarith
    linarith
  exact ⟨hc_sharp, hb_sharp⟩

private lemma cx_minimizer_not_collapsed {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4)
    {βHat : BlockVec 4 1}
    (hmin : IsMinOn (gpvfObj (heteroskedasticGaussianLoss cxWeights) cxDesign
      (blockDesignOp cxDesign (collapseOp cxSizes cxGamma0)) (fun _ _ ↦ lam)) Set.univ βHat) :
    βHat 0 ≠ βHat 1 := by
  intro hcoll
  let a := βHat 0 0
  let b := βHat 2 0
  let c := βHat 3 0
  have hβHat_eq : βHat = cxVec a a b c := by
    have hb1 : βHat 1 0 = a := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcoll.symm
    calc βHat = cxVec (βHat 0 0) (βHat 1 0) (βHat 2 0) (βHat 3 0) := eq_cxVec βHat
      _ = cxVec a a b c := by simp [a, b, c, hb1]
  have hmin_obj : ∀ u v w z, cxObj lam a a b c ≤ cxObj lam u v w z := fun u v w z ↦ by
    have h1 := hmin (Set.mem_univ (cxVec u v w z))
    change gpvfObj (heteroskedasticGaussianLoss cxWeights) cxDesign
      (blockDesignOp cxDesign (collapseOp cxSizes cxGamma0)) (fun _ _ ↦ lam) βHat ≤ _ at h1
    rwa [hβHat_eq, cxObj_eq, cxObj_eq] at h1
  have ha_lo := cx_bound_a_lo hlam0 hmin_obj
  obtain ⟨hb_lo, hb_hi⟩ := cx_bound_b hlam0 hmin_obj
  have hc_hi := cx_bound_c_hi hlam0 hmin_obj
  obtain ⟨hc_sharp, hb_sharp⟩ := cx_sharp_bc (by linarith) (by linarith) hmin_obj
  let δ : ℝ := lam / 28
  have hδ : 0 < δ := by positivity
  have hle := hmin_obj (a - δ) (a - δ) (b - δ) (c - δ)
  dsimp [cxObj] at hle
  have hpen_inv : |a - δ - (a - δ)| + |a - δ - (b - δ)| + |a - δ - (c - δ)| +
      |a - δ - (b - δ)| + |a - δ - (c - δ)| + |b - δ - (c - δ)| =
      |a - a| + |a - b| + |a - c| + |a - b| + |a - c| + |b - c| := by
    simp only [sub_sub_sub_cancel_right]
  rw [hpen_inv] at hle
  have hquad_shift :
      (1 / 2 : ℝ) * ((4 - (a - δ)) ^ 2 + 4 * (4 - (a - δ)) ^ 2 +
        (2 - (b - δ)) ^ 2 + (0 - (c - δ)) ^ 2) -
      (1 / 2 : ℝ) * ((4 - a) ^ 2 + 4 * (4 - a) ^ 2 + (2 - b) ^ 2 + (0 - c) ^ 2) =
      -(5 * (a - 4) + (b - 2) + c) * δ + (7 / 2 : ℝ) * δ ^ 2 := by ring
  have hsum_pos : (1 / 4 : ℝ) * lam ≤ 5 * (a - 4) + (b - 2) + c := by linarith
  have hneg : -(5 * (a - 4) + (b - 2) + c) * δ + (7 / 2 : ℝ) * δ ^ 2 < 0 := by
    dsimp [δ]; nlinarith
  linarith

/-- **Counterexample to unweighted Assumption 1 in nonlinear regression (Theorem 3.1)**:
On the 4-category, 3-group, `p = 1` heteroskedastic Gaussian GLM with contiguous partition
`sizes = ![2, 1, 1]`, identity block designs `X_u = (1)`, observation weights `h = (1, 4, 1, 1)`,
true group vector `γ₀ = (4, 2, 0)` (`β₀ = (4, 4, 2, 0)`), and noiseless response `Y = X β₀`:
1. `sizes = ![2, 1, 1]` is a valid contiguous partition (`IsContiguousPartition 1 sizes`).
2. Unweighted Assumption 1 (`irrepVector X sizes γ₀ ∈ (1 - 1/2) • sameGroupSubdiffSum sizes`)
   holds with `irrepVector X sizes γ₀ = 0`.
3. The Hessian-weighted irrepresentable condition fails (`P_H v₀ - v₀ ∉ sameGroupSubdiffSum sizes`).
4. For every `lam ∈ (0, 1 / 4)`, any global minimizer `βHat` of the GPVF-LASSO objective satisfies
   `βHat 0 ≠ βHat 1`, so `βHat` fails to collapse categories `0` and `1`. -/
theorem theorem_nonlinear_unweighted_irrep_counterexample :
    let sizes : Fin 3 → ℕ := ![2, 1, 1]
    let X : ∀ _ : Fin 4, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let h : ∀ _ : Fin 4, Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 4, fun _ ↦ 1, fun _ ↦ 1]
    let H : RespVec (fun _ : Fin 4 ↦ 1) →ₗ[ℝ] RespVec (fun _ : Fin 4 ↦ 1) :=
      { toFun := fun v ↦ WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun i ↦ h u i * v u i
        map_add' := fun u v ↦ by ext a i; simp [mul_add]
        map_smul' := fun r v ↦ by ext a i; simp; ring }
    let γ₀ : BlockVec 3 1 := WithLp.toLp 2
      ![EuclideanSpace.single 0 4, EuclideanSpace.single 0 2, EuclideanSpace.single 0 0]
    let β₀ : BlockVec 4 1 := collapseOp sizes γ₀
    let Y : RespVec (fun _ : Fin 4 ↦ 1) := blockDesignOp X β₀
    IsContiguousPartition (m := 4) 1 sizes ∧
      irrepVector X sizes γ₀ = 0 ∧
      irrepVector X sizes γ₀ ∈ (1 - (1 / 2 : ℝ)) • sameGroupSubdiffSum sizes ∧
      hessianProjOp sizes X H (betweenSubgrad (m := 4) sizes γ₀) -
        betweenSubgrad (m := 4) sizes γ₀ ∉ sameGroupSubdiffSum sizes ∧
      ∀ lam : ℝ, 0 < lam → lam < 1 / 4 →
        ∀ βHat : BlockVec 4 1,
          IsMinOn (gpvfObj (heteroskedasticGaussianLoss h) X Y (fun _ _ ↦ lam)) Set.univ βHat →
            βHat 0 ≠ βHat 1 :=
  ⟨cx_part, cx_unweighted_irrep.1, cx_unweighted_irrep.2, cx_weighted_irrep_fails,
    fun _ hlam0 hlam1 _ hmin ↦ cx_minimizer_not_collapsed hlam0 hlam1 hmin⟩

private lemma heteroskedastic_asymptotic_grad_conv (N : ℕ) :
    let n : Fin 4 → ℕ := fun _ ↦ (N + 1) ^ 4
    let X : ∀ u : Fin 4, Matrix (Fin (n u)) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let h : ∀ u : Fin 4, Fin (n u) → ℝ := fun u _ ↦ ![1, 4, 1, 1] u
    let Y : RespVec n := blockDesignOp X (collapseOp cxSizes cxGamma0)
    (∀ η : RespVec n,
      HasGradientAt (fun η' ↦ heteroskedasticGaussianLoss h Y η')
        (WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun i ↦ h u i * (η u i - Y u i)) η) ∧
    ConvexOn ℝ Set.univ (heteroskedasticGaussianLoss h Y) := by
  intro n X h Y
  refine ⟨fun η ↦ ?_, ?_⟩
  · let coord (u : Fin 4) (i : Fin (n u)) : RespVec n →L[ℝ] ℝ :=
      { toFun := fun v ↦ v u i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (PiLp.continuous_apply 2 _ i).comp (PiLp.continuous_apply 2 _ u) }
    have hcoord_app : ∀ u i v, coord u i v = v u i := fun _ _ _ ↦ rfl
    have hterm : ∀ u (i : Fin (n u)),
        HasFDerivAt (fun η' : RespVec n ↦ h u i * (Y u i - η' u i) ^ 2)
          ((2 * h u i * (η u i - Y u i)) • coord u i) η := fun u i ↦ by
      have hc : HasFDerivAt (fun η' : RespVec n ↦ Y u i - coord u i η')
          (-(coord u i)) η := ((coord u i).hasFDerivAt.const_sub (Y u i))
      have hsq := (hc.pow 2).const_mul (h u i)
      refine hsq.congr_fderiv ?_
      ext z
      simp only [smul_apply, neg_apply, smul_eq_mul, hcoord_app]
      ring
    have hsum_fderiv : HasFDerivAt
        (fun η' ↦ (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ i : Fin (n u), h u i * (Y u i - η' u i) ^ 2)
        ((1 / 2 : ℝ) • ∑ u : Fin 4, ∑ i : Fin (n u),
          (2 * h u i * (η u i - Y u i)) • coord u i) η :=
      (HasFDerivAt.fun_sum fun u _ ↦ HasFDerivAt.fun_sum fun i _ ↦ hterm u i).const_mul _
    have hfn_eq : (fun η' : RespVec n ↦ heteroskedasticGaussianLoss h Y η') =
        fun η' ↦ (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ i : Fin (n u), h u i * (Y u i - η' u i) ^ 2 :=
      funext fun η' ↦ heteroskedasticGaussianLoss_def h Y η'
    rw [hfn_eq, hasGradientAt_iff_hasFDerivAt]
    refine hsum_fderiv.congr_fderiv ?_
    ext z
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, sum_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hcoord_app]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · refine ⟨convex_univ, fun η₁ _ η₂ _ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    rw [heteroskedasticGaussianLoss_def, heteroskedasticGaussianLoss_def,
      heteroskedasticGaussianLoss_def]
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    have hw_nn : 0 ≤ h u i := by fin_cases u <;> simp [h]
    have hdiff_id : a * (Y u i - η₁ u i) ^ 2 + (1 - a) * (Y u i - η₂ u i) ^ 2 -
        (Y u i - (a * η₁ u i + (1 - a) * η₂ u i)) ^ 2 =
        a * (1 - a) * (η₁ u i - η₂ u i) ^ 2 := by ring
    have hterm_nn : 0 ≤ h u i * (a * (1 - a) * (η₁ u i - η₂ u i) ^ 2) := by positivity
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith

/-- **Asymptotic counterexample to unweighted Theorem 3.1**:
Replicating the 4-category heteroskedastic Gaussian GLM with `n N u = (N + 1) ^ 4`, constant-`1`
block designs `X N`, weights `h = (1, 4, 1, 1)`, true parameter `γ₀ = (4, 2, 0)`, noiseless
response `Y N = X N β₀`, and tuning sequence `lam N = (N + 1) ^ 3`:
1. All unweighted conditions of Theorem 3.1 hold asymptotically: `0 < totalN n N`, `0 < lam N`,
   `√n_N / lam N → 0`, `lam N / n_N → 0`, strict convexity and unique global minimization of
   the GPVF-LASSO objective, an explicit consistent reduced KKT root `γHat N → γ₀`, exact
   first-order Taylor expansion with zero remainder, zero unweighted score residual, and
   unweighted Assumption 1 (`irrepVector (X N) cxSizes γ₀ = 0`).
2. Yet for every `N ≥ 4`, the unique global minimizer `βHat N` fails to collapse categories `0`
   and `1` (`βHat N 0 ≠ βHat N 1`). -/
theorem theorem_nonlinear_unweighted_irrep_asymptotic_counterexample :
    let sizes : Fin 3 → ℕ := ![2, 1, 1]
    let n : ℕ → Fin 4 → ℕ := fun N _ ↦ (N + 1) ^ 4
    let X : ∀ N : ℕ, ∀ u : Fin 4, Matrix (Fin (n N u)) (Fin 1) ℝ := fun _ _ _ _ ↦ 1
    let h : ∀ N : ℕ, ∀ u : Fin 4, Fin (n N u) → ℝ :=
      fun _ u _ ↦ ![1, 4, 1, 1] u
    let γ₀ : BlockVec 3 1 := WithLp.toLp 2
      ![EuclideanSpace.single 0 4, EuclideanSpace.single 0 2, EuclideanSpace.single 0 0]
    let β₀ : BlockVec 4 1 := collapseOp sizes γ₀
    let Y : ∀ N : ℕ, RespVec (n N) := fun N ↦ blockDesignOp (X N) β₀
    let lam : ℕ → ℝ := fun N ↦ ((N + 1 : ℕ) : ℝ) ^ 3
    let γHat : ℕ → BlockVec 3 1 := fun N ↦ WithLp.toLp 2
      ![EuclideanSpace.single 0 (4 - 4 / (5 * ((N + 1 : ℕ) : ℝ))),
        EuclideanSpace.single 0 (2 + 1 / ((N + 1 : ℕ) : ℝ)),
        EuclideanSpace.single 0 (3 / ((N + 1 : ℕ) : ℝ))]
    let gη_hat : ∀ N : ℕ, RespVec (n N) := fun N ↦ WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun i ↦
      h N u i * (blockDesignOp (X N) (collapseOp sizes (γHat N)) u i - Y N u i)
    let gη₀ : ∀ N : ℕ, RespVec (n N) := fun _ ↦ 0
    IsContiguousPartition (m := 4) 1 sizes ∧
      (∀ N, 0 < totalN n N) ∧
      (∀ N, 0 < lam N) ∧
      Tendsto (fun N ↦ √(totalN n N : ℝ) / lam N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ lam N / (totalN n N : ℝ)) atTop (𝓝 0) ∧
      (∀ N, ConvexOn ℝ Set.univ (heteroskedasticGaussianLoss (h N) (Y N))) ∧
      (∀ N, ∃! βHat : BlockVec 4 1,
        IsMinOn (gpvfObj (heteroskedasticGaussianLoss (h N)) (X N) (Y N) (fun _ _ ↦ lam N))
          Set.univ βHat) ∧
      (∀ N, 1 ≤ N →
        HasGradientAt (fun η' ↦ heteroskedasticGaussianLoss (h N) (Y N) η') (gη_hat N)
          (blockDesignOp (X N) (collapseOp sizes (γHat N))) ∧
        -(collapseOp (m := 4) sizes).adjoint ((blockDesignOp (X N)).adjoint (gη_hat N)) =
          lam N • (collapseOp (m := 4) sizes).adjoint (betweenSubgrad (m := 4) sizes (γHat N))) ∧
      Tendsto γHat atTop (𝓝 γ₀) ∧
      (∀ N, HasGradientAt (fun η' ↦ heteroskedasticGaussianLoss (h N) (Y N) η') (gη₀ N)
        (blockDesignOp (X N) β₀)) ∧
      (∀ N u, Function.Injective (X N u).mulVec) ∧
      (∀ N, irrepVector (X N) sizes γ₀ = 0 ∧
        irrepVector (X N) sizes γ₀ ∈ (1 - (1 / 2 : ℝ)) • sameGroupSubdiffSum sizes) ∧
      ∀ N, 4 ≤ N → ∀ βHat : BlockVec 4 1,
        IsMinOn (gpvfObj (heteroskedasticGaussianLoss (h N)) (X N) (Y N) (fun _ _ ↦ lam N))
          Set.univ βHat → βHat 0 ≠ βHat 1 := by
  intro sizes n X h γ₀ β₀ Y lam γHat gη_hat gη₀
  have hsizes_eq : sizes = cxSizes := rfl
  have hγ₀_eq : γ₀ = cxGamma0 := rfl
  have hX_app : ∀ (N : ℕ) (u : Fin 4) (v : EuclideanSpace ℝ (Fin 1)) (i : Fin (n N u)),
      (X N u).toEuclideanLin v i = v 0 := fun N u v i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.toLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    simp [X]
  have hX_adj_app : ∀ (N : ℕ) (u : Fin 4) (y : EuclideanSpace ℝ (Fin (n N u))),
      (X N u).transpose.toEuclideanLin y 0 = ∑ i : Fin (n N u), y i := fun N u y ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp [X]
  have htot : ∀ N : ℕ, totalN n N = 4 * (N + 1) ^ 4 := fun N ↦ by
    rw [totalN_def, Fin.sum_univ_four]
    dsimp [n]; ring
  have htot_pos : ∀ N : ℕ, 0 < totalN n N := fun N ↦ by
    rw [htot]; positivity
  have hlam_pos : ∀ N : ℕ, 0 < lam N := fun N ↦ by
    dsimp [lam]; positivity
  have hlam_lo : Tendsto (fun N ↦ √(totalN n N : ℝ) / lam N) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ √(totalN n N : ℝ) / lam N) =
        fun N : ℕ ↦ 2 * (((N : ℝ) + 1)⁻¹) := funext fun N ↦ by
      rw [htot]
      push_cast
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hsq : √(4 * ((N : ℝ) + 1) ^ 4) = 2 * ((N : ℝ) + 1) ^ 2 := by
        rw [show (4 : ℝ) * ((N : ℝ) + 1) ^ 4 = (2 * ((N : ℝ) + 1) ^ 2) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)
      dsimp [lam]; push_cast; rw [hsq]; field_simp [hN.ne']
    rw [heq]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have hlam_hi : Tendsto (fun N ↦ lam N / (totalN n N : ℝ)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ lam N / (totalN n N : ℝ)) =
        fun N : ℕ ↦ (1 / 4 : ℝ) * (((N : ℝ) + 1)⁻¹) := funext fun N ↦ by
      rw [htot]
      push_cast
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      dsimp [lam]; push_cast; field_simp [hN.ne']
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have hloss_id : ∀ N (η : RespVec (n N)),
      heteroskedasticGaussianLoss (h N) (Y N) η =
        (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ i : Fin (n N u),
          cxWeights u 0 * (Y N u i - η u i) ^ 2 := fun N η ↦ by
    rw [heteroskedasticGaussianLoss_def]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_)
    fin_cases u <;> simp [h, cxWeights]
  have hgrad_loss : ∀ N (η : RespVec (n N)),
      HasGradientAt (fun η' ↦ heteroskedasticGaussianLoss (h N) (Y N) η')
        (WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun i ↦ h N u i * (η u i - Y N u i)) η := fun N ↦
    (heteroskedastic_asymptotic_grad_conv N).1
  have hρ_conv : ∀ N, ConvexOn ℝ Set.univ (heteroskedasticGaussianLoss (h N) (Y N)) := fun N ↦
    (heteroskedastic_asymptotic_grad_conv N).2
  have hobj_scale : ∀ (N : ℕ) (β : BlockVec 4 1),
      gpvfObj (heteroskedasticGaussianLoss (h N)) (X N) (Y N) (fun _ _ ↦ lam N) β =
        ((N + 1 : ℝ) ^ 4) * cxObj ((N + 1 : ℝ)⁻¹) (β 0 0) (β 1 0) (β 2 0) (β 3 0) := by
    intro N β
    have hpen_sc : pairPenalty (fun _ _ ↦ lam N) β =
        ((N + 1 : ℝ) ^ 4) * ((N + 1 : ℝ)⁻¹ *
          (|β 0 0 - β 1 0| + |β 0 0 - β 2 0| + |β 0 0 - β 3 0| +
            |β 1 0 - β 2 0| + |β 1 0 - β 3 0| + |β 2 0 - β 3 0|)) := by
      have hp1 : pairPenalty (fun _ _ ↦ lam N) β =
          ((N + 1 : ℝ) ^ 4) * pairPenalty (fun _ _ ↦ (N + 1 : ℝ)⁻¹) β := by
        rw [pairPenalty_def, pairPenalty_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hN : (N : ℝ) + 1 ≠ 0 := by positivity
        dsimp [lam]; push_cast; field_simp [hN]
      rw [hp1, ← pairPenalty_cxVec (N + 1 : ℝ)⁻¹ (β 0 0) (β 1 0) (β 2 0) (β 3 0), ← eq_cxVec β]
    have hloss_sc : heteroskedasticGaussianLoss (h N) (Y N) (blockDesignOp (X N) β) =
        ((N + 1 : ℝ) ^ 4) * ((1 / 2 : ℝ) *
          ((4 - β 0 0) ^ 2 + 4 * (4 - β 1 0) ^ 2 + (2 - β 2 0) ^ 2 + (0 - β 3 0) ^ 2)) := by
      rw [hloss_id]
      have hterm : ∀ u : Fin 4, ∀ i : Fin (n N u),
          cxWeights u 0 * (Y N u i - blockDesignOp (X N) β u i) ^ 2 =
            cxWeights u 0 * (β₀ u 0 - β u 0) ^ 2 := fun u i ↦ by
        dsimp only [Y]
        rw [blockDesignOp_apply, blockDesignOp_apply, hX_app N u _ i, hX_app N u _ i]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
      have hn_r : ∀ u : Fin 4, (n N u : ℝ) = (N + 1 : ℝ) ^ 4 := fun u ↦ by
        dsimp [n]; push_cast; ring
      simp_rw [hn_r, ← Finset.mul_sum, Fin.sum_univ_four]
      have hβ₀_vals : β₀ 0 0 = 4 ∧ β₀ 1 0 = 4 ∧ β₀ 2 0 = 2 ∧ β₀ 3 0 = 0 := by
        simp [β₀, cx_collapse_apply, hsizes_eq, hγ₀_eq, cxGamma0, cxVec]
      simp [cxWeights, hβ₀_vals]
      ring
    rw [gpvfObj_def, hloss_sc, hpen_sc, cxObj]
    ring
  have huniq : ∀ N : ℕ, ∃! βHat : BlockVec 4 1,
      IsMinOn (gpvfObj (heteroskedasticGaussianLoss (h N)) (X N) (Y N) (fun _ _ ↦ lam N))
        Set.univ βHat := by
    intro N
    let f : BlockVec 4 1 → ℝ :=
      gpvfObj (heteroskedasticGaussianLoss (h N)) (X N) (Y N) (fun _ _ ↦ lam N)
    have hsc : StrictConvexOn ℝ Set.univ f := by
      refine ⟨convex_univ, fun β₁ _ β₂ _ hne a b ha hb hab ↦ ?_⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hpen := (convexOn_pairPenalty (p := 1) (m := 4)
        (fun _ _ _ ↦ (hlam_pos N).le)).2 (Set.mem_univ β₁) (Set.mem_univ β₂) ha.le hb.le hab
      have hβ_lt : 0 < ‖β₁ - β₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
      have hquad_strict :
          heteroskedasticGaussianLoss (h N) (Y N) (blockDesignOp (X N) (a • β₁ + (1 - a) • β₂)) <
            a * heteroskedasticGaussianLoss (h N) (Y N) (blockDesignOp (X N) β₁) +
              (1 - a) * heteroskedasticGaussianLoss (h N) (Y N) (blockDesignOp (X N) β₂) := by
        have hbd1 : ∀ (z : BlockVec 4 1) (u : Fin 4) (i : Fin (n N u)),
            blockDesignOp (X N) z u i = z u 0 := fun z u i ↦ by
          rw [blockDesignOp_apply, hX_app N u _ i]
        rw [hloss_id, hloss_id, hloss_id]
        have hpos_sum : 0 < (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ i : Fin (n N u),
            cxWeights u 0 * (a * (1 - a) * (β₁ u 0 - β₂ u 0) ^ 2) := by
          have hnorm_sum : ‖β₁ - β₂‖ ^ 2 = ∑ u : Fin 4, (β₁ u 0 - β₂ u 0) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
            simp [Real.norm_eq_abs, sq_abs]
          have hmin_w : ∀ u : Fin 4, 1 ≤ cxWeights u 0 := fun u ↦ by
            fin_cases u <;> simp [cxWeights]
          have hn_ge : ∀ u : Fin 4, 1 ≤ (n N u : ℝ) := fun u ↦ by
            dsimp [n]; exact_mod_cast Nat.one_le_pow 4 (N + 1) (Nat.succ_pos N)
          have hlow : (1 / 2 : ℝ) * (a * (1 - a) * ‖β₁ - β₂‖ ^ 2) ≤
              (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ i : Fin (n N u),
                cxWeights u 0 * (a * (1 - a) * (β₁ u 0 - β₂ u 0) ^ 2) := by
            rw [hnorm_sum, Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by norm_num)
            have hne_term : a * (1 - a) * (β₁ u 0 - β₂ u 0) ^ 2 ≤
                ∑ i : Fin (n N u), cxWeights u 0 * (a * (1 - a) * (β₁ u 0 - β₂ u 0) ^ 2) := by
              rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
              have hp : 0 ≤ a * (1 - a) * (β₁ u 0 - β₂ u 0) ^ 2 := by positivity
              calc a * (1 - a) * (β₁ u 0 - β₂ u 0) ^ 2
                  = 1 * (1 * (a * (1 - a) * (β₁ u 0 - β₂ u 0) ^ 2)) := by ring
                _ ≤ (n N u : ℝ) * (cxWeights u 0 * (a * (1 - a) * (β₁ u 0 - β₂ u 0) ^ 2)) :=
                    mul_le_mul (hn_ge u) (mul_le_mul_of_nonneg_right (hmin_w u) hp)
                      (by positivity) (by positivity)
            exact hne_term
          have hpos_a : 0 < (1 / 2 : ℝ) * (a * (1 - a) * ‖β₁ - β₂‖ ^ 2) := by positivity
          linarith
        have hid_diff :
            (a * ((1 / 2 : ℝ) * ∑ u : Fin 4, ∑ i : Fin (n N u),
                cxWeights u 0 * (Y N u i - blockDesignOp (X N) β₁ u i) ^ 2) +
              (1 - a) * ((1 / 2 : ℝ) * ∑ u : Fin 4, ∑ i : Fin (n N u),
                cxWeights u 0 * (Y N u i - blockDesignOp (X N) β₂ u i) ^ 2)) -
            ((1 / 2 : ℝ) * ∑ u : Fin 4, ∑ i : Fin (n N u),
                cxWeights u 0 * (Y N u i - blockDesignOp (X N) (a • β₁ + (1 - a) • β₂) u i) ^ 2) =
            (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ i : Fin (n N u),
              cxWeights u 0 * (a * (1 - a) * (β₁ u 0 - β₂ u 0) ^ 2) := by
          simp_rw [hbd1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring
        linarith
      dsimp only [f]
      rw [gpvfObj_def, gpvfObj_def, gpvfObj_def]
      simp only [smul_eq_mul] at hpen ⊢
      linarith
    have hcont : Continuous f :=
      continuous_gpvfObj (X N) (Y N) (fun _ _ ↦ lam N)
        (continuous_iff_continuousAt.2 fun η ↦ (hgrad_loss N η).differentiableAt.continuousAt)
    let M0 : ℝ := f 0
    have hM0_nn : 0 ≤ M0 := by
      dsimp [M0, f]; rw [hobj_scale]; dsimp [cxObj]
      exact mul_nonneg (by positivity) (add_nonneg (by positivity) (by positivity))
    let R : ℝ := Real.sqrt (max 1 (4 * M0 + 100))
    have hR_pos : 0 < R := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))
    obtain ⟨βStar, _, hβStar_min⟩ := (isCompact_closedBall (0 : BlockVec 4 1) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont.continuousOn
    have hglob : IsMinOn f Set.univ βStar := fun z _ ↦ by
      by_cases hz : z ∈ Metric.closedBall (0 : BlockVec 4 1) R
      · exact hβStar_min hz
      · have hdist : R < ‖z‖ := by
          by_contra hle
          exact hz (Metric.mem_closedBall.2 (by simpa [dist_zero_right] using not_lt.1 hle))
        have hfz_gt : M0 < f z := by
          dsimp [f]; rw [hobj_scale]
          have hN4 : (1 : ℝ) ≤ (N + 1 : ℝ) ^ 4 := by
            exact_mod_cast Nat.one_le_pow 4 (N + 1) (N.succ_pos)
          have hnorm_sq : ‖z‖ ^ 2 = (z 0 0) ^ 2 + (z 1 0) ^ 2 + (z 2 0) ^ 2 + (z 3 0) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
            simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
          have hsq_R : R ^ 2 < ‖z‖ ^ 2 := by
            have := pow_lt_pow_left₀ hdist hR_pos.le (by norm_num : 2 ≠ 0)
            simpa [R, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ max 1 (4 * M0 + 100))] using this
          have hlow : (1 / 4 : ℝ) * ‖z‖ ^ 2 - 25 ≤
              cxObj ((N + 1 : ℝ)⁻¹) (z 0 0) (z 1 0) (z 2 0) (z 3 0) := by
            dsimp [cxObj]; rw [hnorm_sq]
            have hpen_nn : 0 ≤ (N + 1 : ℝ)⁻¹ * (|z 0 0 - z 1 0| + |z 0 0 - z 2 0| +
                |z 0 0 - z 3 0| + |z 1 0 - z 2 0| + |z 1 0 - z 3 0| + |z 2 0 - z 3 0|) := by
              positivity
            nlinarith [sq_nonneg (z 0 0 - 8), sq_nonneg (z 1 0 - 8), sq_nonneg (z 2 0 - 4)]
          have hR2_ge : 4 * M0 + 100 ≤ R ^ 2 := by
            rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ max 1 (4 * M0 + 100))]
            exact le_max_right _ _
          have hcx_gt : M0 < cxObj ((N + 1 : ℝ)⁻¹) (z 0 0) (z 1 0) (z 2 0) (z 3 0) := by linarith
          calc M0 = 1 * M0 := (one_mul _).symm
            _ ≤ (N + 1 : ℝ) ^ 4 * M0 := mul_le_mul_of_nonneg_right hN4 hM0_nn
            _ < (N + 1 : ℝ) ^ 4 * cxObj ((N + 1 : ℝ)⁻¹) (z 0 0) (z 1 0) (z 2 0) (z 3 0) :=
                mul_lt_mul_of_pos_left hcx_gt (by positivity)
        exact (hβStar_min (Metric.mem_closedBall_self hR_pos.le)).trans hfz_gt.le
    refine ⟨βStar, hglob, fun β' hβ' ↦ ?_⟩
    by_contra hne
    have hmid := hsc.2 (Set.mem_univ βStar) (Set.mem_univ β') (Ne.symm hne)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h1 : f βStar ≤ f ((1 / 2 : ℝ) • βStar + (1 / 2 : ℝ) • β') := hglob (Set.mem_univ _)
    have h2 : f β' ≤ f ((1 / 2 : ℝ) • βStar + (1 / 2 : ℝ) • β') := hβ' (Set.mem_univ _)
    simp only [smul_eq_mul] at hmid
    linarith
  have hstat : ∀ N, 1 ≤ N →
      HasGradientAt (fun η' ↦ heteroskedasticGaussianLoss (h N) (Y N) η') (gη_hat N)
        (blockDesignOp (X N) (collapseOp sizes (γHat N))) ∧
      -(collapseOp (m := 4) sizes).adjoint ((blockDesignOp (X N)).adjoint (gη_hat N)) =
        lam N • (collapseOp (m := 4) sizes).adjoint (betweenSubgrad (m := 4) sizes (γHat N)) := by
    intro N hN1
    refine ⟨hgrad_loss N _, ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hN1
    have hg0_gt_g1 : 2 + 1 / ((N : ℝ) + 1) < 4 - 4 / (5 * ((N : ℝ) + 1)) := by
      have h1 : 4 / (5 * ((N : ℝ) + 1)) ≤ 4 / 10 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have h2 : 1 / ((N : ℝ) + 1) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2
      linarith
    have hg1_gt_g2 : 3 / ((N : ℝ) + 1) < 2 + 1 / ((N : ℝ) + 1) := by
      have h1 : 3 / ((N : ℝ) + 1) ≤ 3 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2
      have h2 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith
    have hbt_eq : betweenSubgrad (m := 4) sizes (γHat N) = cxVec 2 2 (-1) (-3) := by
      rw [betweenSubgrad_def, hsizes_eq, cx_collapse_apply]
      have hact : activePairs (m := 4) cxSizes = {(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
        decide
      have hnorm_pos : ∀ c : ℝ, 0 < c → |c|⁻¹ * c = 1 := fun c hc ↦ by
        rw [abs_of_pos hc, inv_mul_cancel₀ hc.ne']
      rw [hact]
      simp only [Finset.sum_insert (by decide : (0, 2) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} :
          Finset (Fin 4 × Fin 4))),
        Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (1, 3), (2, 3)} :
          Finset (Fin 4 × Fin 4))),
        Finset.sum_insert (by decide : (1, 2) ∉ ({(1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))),
        Finset.sum_insert (by decide : (1, 3) ∉ ({(2, 3)} : Finset (Fin 4 × Fin 4))),
        Finset.sum_singleton]
      ext u i; fin_cases i
      have hγ_vals : γHat N 0 0 = 4 - 4 / (5 * ((N : ℝ) + 1)) ∧
          γHat N 1 0 = 2 + 1 / ((N : ℝ) + 1) ∧
          γHat N 2 0 = 3 / ((N : ℝ) + 1) := by
        dsimp [γHat]; norm_num
      have h01 : 0 < γHat N 0 0 - γHat N 1 0 := by linarith
      have h02 : 0 < γHat N 0 0 - γHat N 2 0 := by linarith
      have h12 : 0 < γHat N 1 0 - γHat N 2 0 := by linarith
      fin_cases u <;>
        simp [cxVec, ← PiLp.single_sub, blockEmbed_apply_self, blockEmbed_apply_of_ne] <;>
        simp only [hnorm_pos _ h01, hnorm_pos _ h02, hnorm_pos _ h12] <;> norm_num
    ext u i
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    have hgm0 : groupMembers (m := 4) cxSizes 0 = {0, 1} := by decide
    have hgm1 : groupMembers (m := 4) cxSizes 1 = {2} := by decide
    have hgm2 : groupMembers (m := 4) cxSizes 2 = {3} := by decide
    have hsum_adj : ∀ (v : BlockVec 4 1) (w : Fin 3),
        ((collapseOp (m := 4) sizes).adjoint v) w 0 =
          ∑ k ∈ groupMembers (m := 4) cxSizes w, v k 0 := fun v w ↦ by
      rw [hsizes_eq, adjoint_collapseOp_apply]; simp
    rw [PiLp.neg_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.smul_apply,
      hbt_eq, hsum_adj, hsum_adj]
    have hcomp_g : ∀ k : Fin 4, ((blockDesignOp (X N)).adjoint (gη_hat N)) k 0 =
        ((N + 1 : ℝ) ^ 4) * (h N k ⟨0, by dsimp [n]; positivity⟩ *
          (collapseOp sizes (γHat N) k 0 - β₀ k 0)) := fun k ↦ by
      rw [adjoint_blockDesignOp_apply, hX_adj_app N k]
      have hconst : ∀ j : Fin (n N k),
          (gη_hat N) k j = h N k ⟨0, by dsimp [n]; positivity⟩ *
            (collapseOp sizes (γHat N) k 0 - β₀ k 0) := fun j ↦ by
        change h N k j * (blockDesignOp (X N) (collapseOp sizes (γHat N)) k j -
          blockDesignOp (X N) β₀ k j) = _
        rw [blockDesignOp_apply, blockDesignOp_apply, hX_app N k _ j, hX_app N k _ j]
      simp_rw [hconst, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
      dsimp [n]; push_cast; ring
    have hA_g : collapseOp (m := 4) sizes (γHat N) 0 0 = γHat N 0 0 ∧
        collapseOp (m := 4) sizes (γHat N) 1 0 = γHat N 0 0 ∧
        collapseOp (m := 4) sizes (γHat N) 2 0 = γHat N 1 0 ∧
        collapseOp (m := 4) sizes (γHat N) 3 0 = γHat N 2 0 := by
      simp [hsizes_eq, cx_collapse_apply, cxVec]
    have hβ₀_v : β₀ 0 0 = 4 ∧ β₀ 1 0 = 4 ∧ β₀ 2 0 = 2 ∧ β₀ 3 0 = 0 := by
      simp [β₀, hsizes_eq, cx_collapse_apply, hγ₀_eq, cxGamma0, cxVec]
    have hu3 : ∀ w : Fin 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
    rcases hu3 u with rfl | rfl | rfl
    · simp_rw [hgm0, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
      rw [hcomp_g 0, hcomp_g 1, hA_g.1, hA_g.2.1, hβ₀_v.1, hβ₀_v.2.1]
      simp [h, γHat, cxVec, lam]
      field_simp [hN_pos.ne']; ring
    · simp_rw [hgm1, Finset.sum_singleton]
      rw [hcomp_g 2, hA_g.2.2.1, hβ₀_v.2.2.1]
      simp [h, γHat, cxVec, lam]
      field_simp [hN_pos.ne']
    · simp_rw [hgm2, Finset.sum_singleton]
      rw [hcomp_g 3, hA_g.2.2.2, hβ₀_v.2.2.2]
      simp [h, γHat, cxVec, lam]
      field_simp [hN_pos.ne']
  have hconsist : Tendsto γHat atTop (𝓝 γ₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hinv : Tendsto (fun N : ℕ ↦ (4 : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    filter_upwards [(Metric.tendsto_nhds.1 hinv) ε hε] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hN
    rw [dist_eq_norm]
    have hsq : ‖γHat N - γ₀‖ ^ 2 ≤ (4 * ((N + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
      have hg : γHat N 0 0 = 4 - 4 / (5 * ((N : ℝ) + 1)) ∧
          γHat N 1 0 = 2 + 1 / ((N : ℝ) + 1) ∧ γHat N 2 0 = 3 / ((N : ℝ) + 1) := by
        dsimp [γHat]; norm_num
      have hg0 : γ₀ 0 0 = 4 ∧ γ₀ 1 0 = 2 ∧ γ₀ 2 0 = 0 := by dsimp [γ₀]; norm_num
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
        sq_abs, hg, hg0]
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h1 : (4 - 4 / (5 * ((N : ℝ) + 1)) - 4) ^ 2 =
          (16 / 25 : ℝ) * ((N : ℝ) + 1)⁻¹ ^ 2 := by
        field_simp [hN_pos.ne']; ring
      have h2 : (2 + 1 / ((N : ℝ) + 1) - 2) ^ 2 = ((N : ℝ) + 1)⁻¹ ^ 2 := by
        field_simp [hN_pos.ne']; ring
      have h3 : (3 / ((N : ℝ) + 1) - 0) ^ 2 = 9 * ((N : ℝ) + 1)⁻¹ ^ 2 := by
        field_simp [hN_pos.ne']; ring
      push_cast
      rw [h1, h2, h3]
      nlinarith [sq_nonneg (((N : ℝ) + 1)⁻¹)]
    have hnorm_le : ‖γHat N - γ₀‖ ≤ 4 * ((N + 1 : ℕ) : ℝ)⁻¹ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    exact hnorm_le.trans_lt hN
  have hX_inj : ∀ N u, Function.Injective (X N u).mulVec := fun N u v₁ v₂ hv ↦ by
    ext i; fin_cases i
    have h0 := congrFun hv ⟨0, by dsimp [n]; positivity⟩
    simpa [X, Matrix.mulVec, dotProduct] using h0
  have hirrep : ∀ N, irrepVector (X N) sizes γ₀ = 0 ∧
      irrepVector (X N) sizes γ₀ ∈ (1 - (1 / 2 : ℝ)) • sameGroupSubdiffSum sizes := by
    intro N
    have hgram_sc : ∀ z : BlockVec 4 1, gramOp (X N) z = ((N + 1 : ℝ) ^ 4) • z := fun z ↦ by
      rw [gramOp_def]
      ext u i; have hi0 : i = 0 := Subsingleton.elim _ _; subst hi0
      rw [LinearMap.comp_apply, adjoint_blockDesignOp_apply, blockDesignOp_apply,
        hX_adj_app N u, Finset.sum_congr rfl fun j _ ↦ hX_app N u _ j]
      simp [Finset.sum_const, nsmul_eq_mul, n]
    let γ_v : BlockVec 3 1 := WithLp.toLp 2
      ![EuclideanSpace.single 0 2, EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 (-3)]
    let γ_sc : BlockVec 3 1 := ((N + 1 : ℝ) ^ 4)⁻¹ • γ_v
    have hA_v : collapseOp (m := 4) sizes γ_v = betweenSubgrad (m := 4) sizes γ₀ := by
      rw [hsizes_eq, hγ₀_eq, cx_betweenSubgrad, cx_collapse_apply]; simp [γ_v]
    have hred_apply : reducedGramOp (X N) sizes γ_sc =
        (collapseOp (m := 4) sizes).adjoint (betweenSubgrad (m := 4) sizes γ₀) := by
      rw [← hA_v, reducedGramOp_def, LinearMap.comp_apply, LinearMap.comp_apply, map_smul,
        map_smul, hgram_sc, map_smul, map_smul, smul_smul]
      have hN4 : ((N : ℝ) + 1) ^ 4 ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hN4, one_smul]
    have hinv : linMapInv (reducedGramOp (X N) sizes)
        ((collapseOp (m := 4) sizes).adjoint (betweenSubgrad (m := 4) sizes γ₀)) = γ_sc := by
      rw [← hred_apply]
      exact linMapInv_apply_apply
        (bijective_reducedGramOp cx_part.pos cx_part.sum_eq (hX_inj N)) γ_sc
    have hzero : irrepVector (X N) sizes γ₀ = 0 := by
      rw [irrepVector_def, irrepProj_def, hinv, hgram_sc, map_smul, smul_smul]
      have hN4 : ((N : ℝ) + 1) ^ 4 ≠ 0 := by positivity
      rw [mul_inv_cancel₀ hN4, one_smul, hA_v, sub_self]
    exact ⟨hzero, by rw [hzero]; exact ⟨0, zero_mem_sameGroupSubdiffSum sizes, smul_zero _⟩⟩
  have hfail : ∀ N, 4 ≤ N → ∀ βHat : BlockVec 4 1,
      IsMinOn (gpvfObj (heteroskedasticGaussianLoss (h N)) (X N) (Y N) (fun _ _ ↦ lam N))
        Set.univ βHat → βHat 0 ≠ βHat 1 := by
    intro N hN4 βHat hmin
    have hN1 : (0 : ℝ) < (N + 1 : ℝ)⁻¹ := by positivity
    have hN_lt : (N + 1 : ℝ)⁻¹ < 1 / 4 := by
      have h5 : (5 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hN4
      rw [one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
      linarith
    have hmin_cx : IsMinOn (gpvfObj (heteroskedasticGaussianLoss cxWeights) cxDesign
        (blockDesignOp cxDesign (collapseOp cxSizes cxGamma0))
        (fun _ _ ↦ (N + 1 : ℝ)⁻¹)) Set.univ βHat := fun z _ ↦ by
      have hle := hmin (Set.mem_univ z)
      change gpvfObj (heteroskedasticGaussianLoss (h N)) (X N) (Y N) (fun _ _ ↦ lam N) βHat ≤
        gpvfObj (heteroskedasticGaussianLoss (h N)) (X N) (Y N) (fun _ _ ↦ lam N) z at hle
      rw [hobj_scale, hobj_scale] at hle
      have hpos4 : (0 : ℝ) < (N + 1 : ℝ) ^ 4 := by positivity
      have hcx_le := le_of_mul_le_mul_left hle hpos4
      change gpvfObj (heteroskedasticGaussianLoss cxWeights) cxDesign
          (blockDesignOp cxDesign (collapseOp cxSizes cxGamma0))
          (fun _ _ ↦ (N + 1 : ℝ)⁻¹) βHat ≤
        gpvfObj (heteroskedasticGaussianLoss cxWeights) cxDesign
          (blockDesignOp cxDesign (collapseOp cxSizes cxGamma0))
          (fun _ _ ↦ (N + 1 : ℝ)⁻¹) z
      rw [eq_cxVec βHat, eq_cxVec z, cxObj_eq, cxObj_eq]
      exact hcx_le
    exact cx_minimizer_not_collapsed hN1 hN_lt hmin_cx
  have hgrad0 : ∀ N, HasGradientAt (fun η' ↦ heteroskedasticGaussianLoss (h N) (Y N) η')
      (gη₀ N) (blockDesignOp (X N) β₀) := fun N ↦ by
    have h0 : (WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun i ↦
        h N u i * (blockDesignOp (X N) β₀ u i - Y N u i)) = gη₀ N := by
      ext u i; simp [gη₀, Y]
    simpa only [h0] using hgrad_loss N (blockDesignOp (X N) β₀)
  refine ⟨cx_part, htot_pos, hlam_pos, hlam_lo, hlam_hi, hρ_conv, huniq, hstat, hconsist,
    hgrad0, hX_inj, hirrep, hfail⟩

end HeteroskedasticCounterexample

end Papers.arxiv_2511_06542
