module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Operator
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tensor-Train Perturbation Bound (`arXiv:2512.03333`)

Formalizes the unfolding matricizations, boundary and interior core left-invertibility,
hybrid telescoping tensor-train decomposition, and global relative Frobenius perturbation bound
for tensor trains (`\label{lemma: perturbational bound for TT}`, `sn-article.tex:752-940`).

## Main declarations

* `ttFrobNorm`, `corePhysMat`, `coreFirstMat`, `coreLastMat`, `spliceSiteIdx`, `siteUnfolding`.
* `frobenius_norm_le_spectralNorm_pinv_mul`, `frobenius_norm_diff_mul_le`.
* `ttSuffixSubMat`, `hybridTT`, `hybridKronFactor`, `baseKronFactor`,
  `siteUnfolding_hybridTT_sub_eq`, `siteUnfolding_hybridTT_castSucc_sub_eq`,
  `siteUnfolding_eval_eq`, `ttFrobNorm_hybridTT_step_le`.
* `ttCoreCondConst`, `exp_le_one_add_two_mul`, `ttFrobNorm_pos_of_injective`,
  `tt_perturbation_bound`, `tt_perturbation_bound_mul`, `tt_perturbation_bound_of_rank_eq`,
  `exists_tt_perturbation_witness`.
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius

/-! ### 1. Private Frobenius, Pseudoinverse, and Sub-Chain Helpers -/

private lemma suffix_induction {d : ℕ} (P : (k : ℕ) → k ≤ d → Prop) (hd : P d le_rfl)
    (hstep : ∀ k (hk : k < d), P (k + 1) hk → P k hk.le) (k : ℕ) (hk : k ≤ d) : P k hk := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd
    exact hd
  | succ m ih =>
    have hlt : k < d := by omega
    exact hstep k hlt (ih (k + 1) hlt (by omega))

private lemma frobenius_norm_sq_eq_sum_sq {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma frobenius_norm_mul_le {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul A B).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm A) (norm_nonneg B))

private lemma pinv_mul_self_eq_one {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J ℝ} (hA : Function.Injective A.mulVec) : A.pinv * A = 1 := by
  have hunit : IsUnit (Aᴴ * A) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (Aᴴ * A) hdet]

private lemma mulVec_injective_iff_rank_eq_card {I J : Type*} [Finite I] [Fintype J]
    (A : Matrix I J ℝ) :
    Function.Injective A.mulVec ↔ A.rank = Fintype.card J := by
  have := Fintype.ofFinite I
  classical
  exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).symm.trans
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A)

private lemma submatrix_cols_mulVec_injective_iff {I J J' : Type*} [Finite I] [Fintype J]
    [Fintype J'] (A : Matrix I J ℝ) (e : J' ≃ J) :
    Function.Injective (A.submatrix (Equiv.refl I) e).mulVec ↔ Function.Injective A.mulVec := by
  have := Fintype.ofFinite I
  have hmul : ∀ x : J' → ℝ, (A.submatrix (Equiv.refl I) e) *ᵥ x = A *ᵥ (x ∘ e.symm) := fun x ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply,
      Function.comp_apply]
    refine (Finset.sum_congr rfl fun j' _ ↦ ?_).trans (e.sum_comp fun j ↦ A i j * x (e.symm j))
    rw [e.symm_apply_apply]
  constructor
  · intro h y₁ y₂ hy
    have heq : (y₁ ∘ e) = (y₂ ∘ e) := h (by
      simpa only [hmul, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hy)
    funext j
    simpa using congr_fun heq (e.symm j)
  · intro h x₁ x₂ hx
    have heq : (x₁ ∘ e.symm) = (x₂ ∘ e.symm) := h (by simpa only [hmul] using hx)
    funext j'
    simpa using congr_fun heq (e j')

private lemma submatrix_cols_pinv {I J J' : Type*} [Fintype I] [Fintype J] [Fintype J']
    (A : Matrix I J ℝ) (e : J' ≃ J) :
    (A.submatrix (Equiv.refl I) e).pinv = A.pinv.submatrix e (Equiv.refl I) := by
  set B : Matrix I J' ℝ := A.submatrix (Equiv.refl I) e
  set G : Matrix J' I ℝ := A.pinv.submatrix e (Equiv.refl I)
  have hBG : B * G = A * A.pinv := by
    ext i₁ i₂
    simp only [B, G, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl_apply]
    exact e.sum_comp fun j ↦ A i₁ j * A.pinv j i₂
  have hGB : G * B = (A.pinv * A).submatrix e e := by
    ext j₁ j₂
    simp only [B, G, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl_apply]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr ?_)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [hBG]
    simp only [B, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl_apply]
    simpa only [Matrix.mul_apply] using congr_fun (congr_fun (Matrix.mul_pinv_mul_self A) i) (e j)
  · rw [Matrix.mul_assoc, hBG]
    have hpa : A.pinv * (A * A.pinv) = A.pinv := by
      rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
    ext j i
    simpa only [G, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl_apply] using
      congr_fun (congr_fun hpa (e j)) i
  · rw [hBG]
    exact Matrix.isHermitian_mul_pinv A
  · rw [hGB]
    ext j₁ j₂
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, star_trivial]
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      (congr_fun (congr_fun (Matrix.isHermitian_pinv_mul A).eq (e j₂)) (e j₁)).symm

private lemma spectralNorm_submatrix_rows {I J J' : Type*} [Fintype I] [Fintype J] [Fintype J']
    [DecidableEq I] (M : Matrix J I ℝ) (e : J' ≃ J) :
    Matrix.spectralNorm (M.submatrix e (Equiv.refl I)) = Matrix.spectralNorm M := by
  have hnorm_eq : ∀ x : EuclideanSpace ℝ I,
      ‖(M.submatrix e (Equiv.refl I)).toEuclideanLin x‖ = ‖M.toEuclideanLin x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_congr rfl fun j' _ ↦ ?_).trans
      (e.sum_comp fun j ↦ ‖M.toEuclideanLin x j‖ ^ 2)
    change ‖((M.submatrix e (Equiv.refl I)) *ᵥ x.ofLp) j'‖ ^ 2 = ‖(M *ᵥ x.ofLp) (e j')‖ ^ 2
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg M)]
    intro x
    rw [hnorm_eq]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm M x
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)]
    intro x
    rw [← hnorm_eq]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm _ x

private lemma frobenius_norm_submatrix_cols {I J J' : Type*} [Fintype I] [Fintype J] [Fintype J']
    (A : Matrix I J ℝ) (e : J' ≃ J) : ‖A.submatrix (Equiv.refl I) e‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  exact Finset.sum_congr rfl fun i _ ↦ e.sum_comp fun j ↦ (A i j) ^ 2

private lemma prefixSubMat_zero_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (h0 : 0 ≤ d)
    (u : (q : {q : Fin d // q.1 < 0}) → Fin (m q.1)) :
    T.prefixSubMat 0 h0 u = 1 := rfl

private lemma prefixSubMat_succ_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (k : ℕ) (hk : k + 1 ≤ d)
    (u : (q : {q : Fin d // q.1 < k + 1}) → Fin (m q.1)) :
    T.prefixSubMat (k + 1) hk u =
      T.prefixSubMat k (Nat.le_of_succ_le hk) (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩) *
        T.slice ⟨k, hk⟩ (u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) := rfl

/-- Restricted `k`-suffix matrix chain depending solely on suffix coordinates `k ≤ q`, agreeing
with `TensorTrain.TTDecomposition.suffixSubMat` and equipped with public boundary and step laws. -/
def ttSuffixSubMat {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (k : ℕ) (hk : k ≤ d)
    (v : (q : {q : Fin d // k ≤ q.1}) → Fin (m q.1)) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨d, Nat.lt_succ_self d⟩)) ℝ :=
  if hlt : k < d then
    T.slice ⟨k, hlt⟩ (v ⟨⟨k, hlt⟩, le_rfl⟩) *
      ttSuffixSubMat T (k + 1) hlt (fun q ↦ v ⟨q.1, Nat.le_of_succ_le q.2⟩)
  else Matrix.of fun α β ↦ if α.1 = β.1 then 1 else 0
termination_by d - k
decreasing_by omega

/-- Base case `k = d` of `ttSuffixSubMat`. -/
@[simp] theorem ttSuffixSubMat_last {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ)
    (v : (q : {q : Fin d // d ≤ q.1}) → Fin (m q.1)) :
    ttSuffixSubMat T d le_rfl v = 1 := by
  rw [ttSuffixSubMat, dite_eq_right (Nat.lt_irrefl d)]
  ext α β; simp [Matrix.one_apply, Fin.ext_iff]

/-- Step equation `k < d` of `ttSuffixSubMat`. -/
theorem ttSuffixSubMat_eq_slice_mul {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (k : ℕ) (hk : k < d)
    (v : (q : {q : Fin d // k ≤ q.1}) → Fin (m q.1)) :
    ttSuffixSubMat T k hk.le v = T.slice ⟨k, hk⟩ (v ⟨⟨k, hk⟩, le_rfl⟩) *
      ttSuffixSubMat T (k + 1) hk (fun q ↦ v ⟨q.1, Nat.le_of_succ_le q.2⟩) := by
  rw [ttSuffixSubMat, dite_eq_left hk]

private lemma prefixSubMat_eq_prefixMat {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (k : ℕ) (hk : k ≤ d)
    (i : (q : Fin d) → Fin (m q)) :
    T.prefixSubMat k hk (fun q ↦ i q.1) = T.prefixMat k hk i := by
  induction k with
  | zero =>
    rw [prefixSubMat_zero_eq, TensorTrain.TTDecomposition.prefixMat_zero]
  | succ k ih =>
    rw [prefixSubMat_succ_eq, ih (Nat.le_of_succ_le hk), TensorTrain.TTDecomposition.prefixMat_succ]

private lemma ttSuffixSubMat_eq_suffixMat {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (k : ℕ) (hk : k ≤ d)
    (i : (q : Fin d) → Fin (m q)) :
    ttSuffixSubMat T k hk (fun q ↦ i q.1) = T.suffixMat k hk i := by
  refine suffix_induction (fun k hk ↦ ttSuffixSubMat T k hk (fun q ↦ i q.1) = T.suffixMat k hk i)
    ?_ (fun k hlt ih ↦ ?_) k hk
  · rw [ttSuffixSubMat_last, TensorTrain.TTDecomposition.suffixMat_last]
  · rw [ttSuffixSubMat_eq_slice_mul T k hlt, T.suffixMat_eq_slice_mul k hlt, ih]

private lemma prefixSubMat_congr_cores {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {T₁ T₂ : TensorTrain.TTDecomposition d m r ℝ} (k : ℕ) (hk : k ≤ d)
    (hcores : ∀ q : Fin d, q.1 < k → T₁.cores q = T₂.cores q)
    (u : (q : {q : Fin d // q.1 < k}) → Fin (m q.1)) :
    T₁.prefixSubMat k hk u = T₂.prefixSubMat k hk u := by
  induction k with
  | zero =>
    rw [prefixSubMat_zero_eq, prefixSubMat_zero_eq]
  | succ k ih =>
    rw [prefixSubMat_succ_eq, prefixSubMat_succ_eq,
      ih (Nat.le_of_succ_le hk) (fun q hq ↦ hcores q (Nat.lt_succ_of_lt hq))]
    congr 1
    ext α β
    simp [TensorTrain.TTDecomposition.slice_apply, hcores ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma ttSuffixSubMat_congr_cores {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {T₁ T₂ : TensorTrain.TTDecomposition d m r ℝ} (k : ℕ) (hk : k ≤ d)
    (hcores : ∀ q : Fin d, k ≤ q.1 → T₁.cores q = T₂.cores q)
    (v : (q : {q : Fin d // k ≤ q.1}) → Fin (m q.1)) :
    ttSuffixSubMat T₁ k hk v = ttSuffixSubMat T₂ k hk v := by
  refine suffix_induction (fun k hk ↦ (∀ q : Fin d, k ≤ q.1 → T₁.cores q = T₂.cores q) →
      ∀ v : (q : {q : Fin d // k ≤ q.1}) → Fin (m q.1),
        ttSuffixSubMat T₁ k hk v = ttSuffixSubMat T₂ k hk v)
    (fun _ _ ↦ by rw [ttSuffixSubMat_last, ttSuffixSubMat_last])
    (fun k hlt ih h' v ↦ by
      rw [ttSuffixSubMat_eq_slice_mul T₁ k hlt, ttSuffixSubMat_eq_slice_mul T₂ k hlt,
        ih (fun q hq ↦ h' q (Nat.le_of_succ_le hq)) _]
      congr 1
      ext α β
      simp [TensorTrain.TTDecomposition.slice_apply, h' ⟨k, hlt⟩ le_rfl])
    k hk hcores v

/-! ### 2. Unfolding Matricizations and TT Tensor Frobenius Norms -/

/-- Frobenius norm `‖X‖_F` of a `d`-mode tensor `X`, realized as the Frobenius norm of its
`0`-th prefix unfolding `TensorTrain.prefixUnfolding X 0`. -/
noncomputable def ttFrobNorm {d : ℕ} {m : Fin d → ℕ} (X : ((q : Fin d) → Fin (m q)) → ℝ) : ℝ :=
  ‖TensorTrain.prefixUnfolding X 0‖

/-- Definitional expansion of `ttFrobNorm`. -/
theorem ttFrobNorm_def {d : ℕ} {m : Fin d → ℕ} (X : ((q : Fin d) → Fin (m q)) → ℝ) :
    ttFrobNorm X = ‖TensorTrain.prefixUnfolding X 0‖ := by rfl

/-- `ttFrobNorm` is nonnegative. -/
theorem ttFrobNorm_nonneg {d : ℕ} {m : Fin d → ℕ} (X : ((q : Fin d) → Fin (m q)) → ℝ) :
    0 ≤ ttFrobNorm X := norm_nonneg _

/-- The squared TT Frobenius norm equals the sum of squared entries `∑ i, (X i) ^ 2`. -/
theorem ttFrobNorm_sq_eq_sum_sq {d : ℕ} {m : Fin d → ℕ}
    (X : ((q : Fin d) → Fin (m q)) → ℝ) :
    ttFrobNorm X ^ 2 = ∑ i : (q : Fin d) → Fin (m q), (X i) ^ 2 := by
  rw [ttFrobNorm_def, frobenius_norm_sq_eq_sum_sq]
  have hprod : (∑ u, ∑ v, (TensorTrain.prefixUnfolding X 0 u v) ^ 2) =
      ∑ p : ((q : {q : Fin d // q.1 < 0}) → Fin (m q.1)) ×
          ((q : {q : Fin d // 0 ≤ q.1}) → Fin (m q.1)),
        (X (TensorTrain.spliceIdxEquiv d m 0 p)) ^ 2 := by
    rw [Fintype.sum_prod_type]; rfl
  exact hprod.trans ((TensorTrain.spliceIdxEquiv d m 0).sum_comp fun i ↦ (X i) ^ 2)

/-- Closed-form square-root formula for `ttFrobNorm`. -/
theorem ttFrobNorm_eq_sqrt_sum_sq {d : ℕ} {m : Fin d → ℕ}
    (X : ((q : Fin d) → Fin (m q)) → ℝ) :
    ttFrobNorm X = Real.sqrt (∑ i : (q : Fin d) → Fin (m q), (X i) ^ 2) := by
  rw [← ttFrobNorm_sq_eq_sum_sq, Real.sqrt_sq (ttFrobNorm_nonneg X)]

/-- The TT Frobenius norm of the zero tensor is `0`. -/
@[simp] theorem ttFrobNorm_zero {d : ℕ} {m : Fin d → ℕ} :
    ttFrobNorm (0 : ((q : Fin d) → Fin (m q)) → ℝ) = 0 := by
  simp [ttFrobNorm_def]

/-- Negation preserves `ttFrobNorm`. -/
@[simp] theorem ttFrobNorm_neg {d : ℕ} {m : Fin d → ℕ}
    (X : ((q : Fin d) → Fin (m q)) → ℝ) : ttFrobNorm (-X) = ttFrobNorm X := by
  rw [ttFrobNorm_def, ttFrobNorm_def, show TensorTrain.prefixUnfolding (-X) 0 =
    -TensorTrain.prefixUnfolding X 0 by ext; rfl, norm_neg]

/-- Triangle inequality for `ttFrobNorm`. -/
theorem ttFrobNorm_add_le {d : ℕ} {m : Fin d → ℕ}
    (X Y : ((q : Fin d) → Fin (m q)) → ℝ) :
    ttFrobNorm (X + Y) ≤ ttFrobNorm X + ttFrobNorm Y := by
  rw [ttFrobNorm_def, ttFrobNorm_def, ttFrobNorm_def, show TensorTrain.prefixUnfolding (X + Y) 0 =
    TensorTrain.prefixUnfolding X 0 + TensorTrain.prefixUnfolding Y 0 by ext; rfl]
  exact norm_add_le _ _

/-- Symmetry of `ttFrobNorm (X - Y)` in `X` and `Y`. -/
theorem ttFrobNorm_sub_rev {d : ℕ} {m : Fin d → ℕ}
    (X Y : ((q : Fin d) → Fin (m q)) → ℝ) :
    ttFrobNorm (X - Y) = ttFrobNorm (Y - X) := by
  rw [← ttFrobNorm_neg (X - Y), neg_sub]

/-- `ttFrobNorm X = 0` if and only if `X = 0`. -/
theorem ttFrobNorm_eq_zero_iff {d : ℕ} {m : Fin d → ℕ}
    (X : ((q : Fin d) → Fin (m q)) → ℝ) :
    ttFrobNorm X = 0 ↔ X = 0 := by
  rw [ttFrobNorm_def, norm_eq_zero, TensorTrain.prefixUnfolding_eq_zero_iff]

/-- Physical-mode-vs-bond unfolding `F_k(i_k; (α_{k-1}, α_k))` of a three-way core `G`. -/
def corePhysMat {rL phys rR : ℕ} (G : Fin rL → Fin phys → Fin rR → ℝ) :
    Matrix (Fin phys) (Fin rL × Fin rR) ℝ :=
  Matrix.of fun i p ↦ G p.1 i p.2

/-- Definitional expansion of `corePhysMat`. -/
theorem corePhysMat_def {rL phys rR : ℕ} (G : Fin rL → Fin phys → Fin rR → ℝ) :
    corePhysMat G = Matrix.of fun i p ↦ G p.1 i p.2 := by rfl

/-- Entrywise evaluation of `corePhysMat`. -/
@[simp] theorem corePhysMat_apply {rL phys rR : ℕ} (G : Fin rL → Fin phys → Fin rR → ℝ)
    (i : Fin phys) (p : Fin rL × Fin rR) : corePhysMat G i p = G p.1 i p.2 := by rfl

/-- Linearity of `corePhysMat` with respect to subtraction. -/
theorem corePhysMat_sub {rL phys rR : ℕ} (G H : Fin rL → Fin phys → Fin rR → ℝ) :
    corePhysMat (G - H) = corePhysMat G - corePhysMat H := by
  ext i p; rfl

/-- Negation commutes with `corePhysMat`. -/
theorem corePhysMat_neg {rL phys rR : ℕ} (G : Fin rL → Fin phys → Fin rR → ℝ) :
    corePhysMat (-G) = -corePhysMat G := by
  ext i p; rfl

/-- `corePhysMat G` and `TensorTrain.coreLeftMat G` have identical Frobenius norms. -/
theorem frobenius_norm_corePhysMat_eq_coreLeftMat {rL phys rR : ℕ}
    (G : Fin rL → Fin phys → Fin rR → ℝ) :
    ‖corePhysMat G‖ = ‖TensorTrain.coreLeftMat G‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [corePhysMat_apply, TensorTrain.coreLeftMat_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private def coreFirstEquiv {rL rR : ℕ} (hrL : rL = 1) : Fin rR ≃ Fin rL × Fin rR where
  toFun β := (⟨0, hrL ▸ Nat.zero_lt_one⟩, β)
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := Prod.ext (Fin.ext (by have := p.1.2; omega)) rfl

private def coreLastEquiv {rL rR : ℕ} (hrR : rR = 1) : Fin rL ≃ Fin rL × Fin rR where
  toFun α := (α, ⟨0, hrR ▸ Nat.zero_lt_one⟩)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Fin.ext (by have := p.2.2; omega))

/-- Unbundled left-boundary core matricization `F_1(i_1; α_1)` when `rL = 1`. -/
def coreFirstMat {rL phys rR : ℕ} (hrL : rL = 1) (G : Fin rL → Fin phys → Fin rR → ℝ) :
    Matrix (Fin phys) (Fin rR) ℝ :=
  Matrix.of fun i β ↦ G ⟨0, hrL ▸ Nat.zero_lt_one⟩ i β

/-- Definitional expansion of `coreFirstMat`. -/
theorem coreFirstMat_def {rL phys rR : ℕ} (hrL : rL = 1) (G : Fin rL → Fin phys → Fin rR → ℝ) :
    coreFirstMat hrL G = Matrix.of fun i β ↦ G ⟨0, hrL ▸ Nat.zero_lt_one⟩ i β := by rfl

/-- Entrywise evaluation of `coreFirstMat`. -/
@[simp] theorem coreFirstMat_apply {rL phys rR : ℕ} (hrL : rL = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) (i : Fin phys) (β : Fin rR) :
    coreFirstMat hrL G i β = G ⟨0, hrL ▸ Nat.zero_lt_one⟩ i β := by rfl

private lemma coreFirstMat_eq_submatrix {rL phys rR : ℕ} (hrL : rL = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) :
    coreFirstMat hrL G =
      (corePhysMat G).submatrix (Equiv.refl (Fin phys)) (coreFirstEquiv hrL) := by
  ext i β; rfl

/-- Unbundled right-boundary core matricization `F_d(i_d; α_{d-1})` when `rR = 1`. -/
def coreLastMat {rL phys rR : ℕ} (hrR : rR = 1) (G : Fin rL → Fin phys → Fin rR → ℝ) :
    Matrix (Fin phys) (Fin rL) ℝ :=
  Matrix.of fun i α ↦ G α i ⟨0, hrR ▸ Nat.zero_lt_one⟩

/-- Definitional expansion of `coreLastMat`. -/
theorem coreLastMat_def {rL phys rR : ℕ} (hrR : rR = 1) (G : Fin rL → Fin phys → Fin rR → ℝ) :
    coreLastMat hrR G = Matrix.of fun i α ↦ G α i ⟨0, hrR ▸ Nat.zero_lt_one⟩ := by rfl

/-- Entrywise evaluation of `coreLastMat`. -/
@[simp] theorem coreLastMat_apply {rL phys rR : ℕ} (hrR : rR = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) (i : Fin phys) (α : Fin rL) :
    coreLastMat hrR G i α = G α i ⟨0, hrR ▸ Nat.zero_lt_one⟩ := by rfl

private lemma coreLastMat_eq_submatrix {rL phys rR : ℕ} (hrR : rR = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) :
    coreLastMat hrR G = (corePhysMat G).submatrix (Equiv.refl (Fin phys)) (coreLastEquiv hrR) := by
  ext i α; rfl

/-- Rank equality between `corePhysMat G` and `coreFirstMat hrL G` when `rL = 1`. -/
theorem rank_corePhysMat_eq_coreFirstMat {rL phys rR : ℕ} (hrL : rL = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) :
    (corePhysMat G).rank = (coreFirstMat hrL G).rank := by
  rw [coreFirstMat_eq_submatrix, Matrix.rank_submatrix _ (Equiv.refl _) (coreFirstEquiv hrL)]

/-- Rank equality between `corePhysMat G` and `coreLastMat hrR G` when `rR = 1`. -/
theorem rank_corePhysMat_eq_coreLastMat {rL phys rR : ℕ} (hrR : rR = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) :
    (corePhysMat G).rank = (coreLastMat hrR G).rank := by
  rw [coreLastMat_eq_submatrix, Matrix.rank_submatrix _ (Equiv.refl _) (coreLastEquiv hrR)]

/-- Pseudoinverse spectral-norm equality between `corePhysMat G` and `coreFirstMat hrL G`. -/
theorem spectralNorm_pinv_corePhysMat_eq_coreFirstMat {rL phys rR : ℕ} (hrL : rL = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) :
    Matrix.spectralNorm (corePhysMat G).pinv = Matrix.spectralNorm (coreFirstMat hrL G).pinv := by
  rw [coreFirstMat_eq_submatrix, submatrix_cols_pinv, spectralNorm_submatrix_rows]

/-- Pseudoinverse spectral-norm equality between `corePhysMat G` and `coreLastMat hrR G`. -/
theorem spectralNorm_pinv_corePhysMat_eq_coreLastMat {rL phys rR : ℕ} (hrR : rR = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) :
    Matrix.spectralNorm (corePhysMat G).pinv = Matrix.spectralNorm (coreLastMat hrR G).pinv := by
  rw [coreLastMat_eq_submatrix, submatrix_cols_pinv, spectralNorm_submatrix_rows]

/-- Frobenius-norm equality between `corePhysMat G` and `coreFirstMat hrL G`. -/
theorem frobenius_norm_corePhysMat_eq_coreFirstMat {rL phys rR : ℕ} (hrL : rL = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) :
    ‖corePhysMat G‖ = ‖coreFirstMat hrL G‖ := by
  rw [coreFirstMat_eq_submatrix, frobenius_norm_submatrix_cols]

/-- Frobenius-norm equality between `corePhysMat G` and `coreLastMat hrR G`. -/
theorem frobenius_norm_corePhysMat_eq_coreLastMat {rL phys rR : ℕ} (hrR : rR = 1)
    (G : Fin rL → Fin phys → Fin rR → ℝ) :
    ‖corePhysMat G‖ = ‖coreLastMat hrR G‖ := by
  rw [coreLastMat_eq_submatrix, frobenius_norm_submatrix_cols]

/-- At core `0` with `r 0 = 1`, injectivity of `corePhysMat` equals injectivity of the unbundled
boundary matrix `coreFirstMat` (`F_1(i_1; α_1)`). -/
theorem corePhysMat_zero_injective_iff {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) (hr0 : r 0 = 1) (F : TensorTrain.TTDecomposition d m r ℝ) :
    Function.Injective (corePhysMat (F.cores ⟨0, hd⟩)).mulVec ↔
      Function.Injective (coreFirstMat hr0 (F.cores ⟨0, hd⟩)).mulVec := by
  have hr0' : r (⟨0, hd⟩ : Fin d).castSucc = 1 := hr0
  have heq : coreFirstMat hr0 (F.cores ⟨0, hd⟩) =
      (corePhysMat (F.cores ⟨0, hd⟩)).submatrix (Equiv.refl _) (coreFirstEquiv hr0') := rfl
  rw [heq, submatrix_cols_mulVec_injective_iff]

/-- At core `d - 1` with `r (Fin.last d) = 1`, injectivity of `corePhysMat` equals injectivity
of the unbundled boundary matrix `coreLastMat` (`F_d(i_d; α_{d-1})`). -/
theorem corePhysMat_last_injective_iff {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) (hrd : r (Fin.last d) = 1) (F : TensorTrain.TTDecomposition d m r ℝ) :
    Function.Injective (corePhysMat (F.cores ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)).mulVec ↔
      Function.Injective (coreLastMat
        (show r (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d).succ = 1 from
          (congr_arg r (Fin.ext (Nat.sub_add_cancel hd))).trans hrd)
        (F.cores ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)).mulVec := by
  have hrLast : r (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d).succ = 1 :=
    (congr_arg r (Fin.ext (Nat.sub_add_cancel hd))).trans hrd
  have heq : coreLastMat hrLast (F.cores ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) =
      (corePhysMat (F.cores ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)).submatrix
        (Equiv.refl _) (coreLastEquiv hrLast) := rfl
  rw [heq, submatrix_cols_mulVec_injective_iff]

/-- Splices a mode-`k` index `i`, prefix indices `u` (`q < k`), and suffix indices `v` (`k < q`)
into a full `Fin d` multi-index. -/
def spliceSiteIdx {d : ℕ} {m : Fin d → ℕ} (k : Fin d) (i : Fin (m k))
    (u : (q : {q : Fin d // q.1 < k.1}) → Fin (m q.1))
    (v : (q : {q : Fin d // k.1 < q.1}) → Fin (m q.1)) (q : Fin d) : Fin (m q) :=
  if hlt : q.1 < k.1 then u ⟨q, hlt⟩
  else if hgt : k.1 < q.1 then v ⟨q, hgt⟩
  else Fin.cast (congr_arg m (Fin.ext (by omega))) i

/-- Definitional expansion of `spliceSiteIdx`. -/
theorem spliceSiteIdx_def {d : ℕ} {m : Fin d → ℕ} (k : Fin d) (i : Fin (m k))
    (u : (q : {q : Fin d // q.1 < k.1}) → Fin (m q.1))
    (v : (q : {q : Fin d // k.1 < q.1}) → Fin (m q.1)) (q : Fin d) :
    spliceSiteIdx k i u v q =
      if hlt : q.1 < k.1 then u ⟨q, hlt⟩
      else if hgt : k.1 < q.1 then v ⟨q, hgt⟩
      else Fin.cast (congr_arg m (Fin.ext (by omega))) i := by rfl

/-- Evaluating `spliceSiteIdx` on a prefix index `q.1 < k.1`. -/
@[simp] theorem spliceSiteIdx_of_lt {d : ℕ} {m : Fin d → ℕ} {k : Fin d} (i : Fin (m k))
    (u : (q : {q : Fin d // q.1 < k.1}) → Fin (m q.1))
    (v : (q : {q : Fin d // k.1 < q.1}) → Fin (m q.1)) {q : Fin d} (hq : q.1 < k.1) :
    spliceSiteIdx k i u v q = u ⟨q, hq⟩ := by
  rw [spliceSiteIdx_def, dite_eq_left hq]

/-- Evaluating `spliceSiteIdx` on a suffix index `k.1 < q.1`. -/
@[simp] theorem spliceSiteIdx_of_gt {d : ℕ} {m : Fin d → ℕ} {k : Fin d} (i : Fin (m k))
    (u : (q : {q : Fin d // q.1 < k.1}) → Fin (m q.1))
    (v : (q : {q : Fin d // k.1 < q.1}) → Fin (m q.1)) {q : Fin d} (hq : k.1 < q.1) :
    spliceSiteIdx k i u v q = v ⟨q, hq⟩ := by
  rw [spliceSiteIdx_def, dite_eq_right (Nat.not_lt_of_gt hq), dite_eq_left hq]

/-- Evaluating `spliceSiteIdx` at the active site `k`. -/
@[simp] theorem spliceSiteIdx_self {d : ℕ} {m : Fin d → ℕ} (k : Fin d) (i : Fin (m k))
    (u : (q : {q : Fin d // q.1 < k.1}) → Fin (m q.1))
    (v : (q : {q : Fin d // k.1 < q.1}) → Fin (m q.1)) :
    spliceSiteIdx k i u v k = i := by
  rw [spliceSiteIdx_def, dite_eq_right (Nat.lt_irrefl k.1), dite_eq_right (Nat.lt_irrefl k.1)]
  rfl

private def spliceSiteIdxEquiv (d : ℕ) (m : Fin d → ℕ) (k : Fin d) :
    (Fin (m k) ×
      (((q : {q : Fin d // q.1 < k.1}) → Fin (m q.1)) ×
        ((q : {q : Fin d // k.1 < q.1}) → Fin (m q.1)))) ≃
    ((q : Fin d) → Fin (m q)) where
  toFun p := spliceSiteIdx k p.1 p.2.1 p.2.2
  invFun x := (x k, (fun q ↦ x q.1, fun q ↦ x q.1))
  left_inv := fun ⟨i, u, v⟩ ↦ Prod.ext (spliceSiteIdx_self k i u v) <| Prod.ext
    (funext fun ⟨q, hq⟩ ↦ spliceSiteIdx_of_lt i u v hq)
    (funext fun ⟨q, hq⟩ ↦ spliceSiteIdx_of_gt i u v hq)
  right_inv x := funext fun q ↦ by
    by_cases hlt : q.1 < k.1
    · exact spliceSiteIdx_of_lt (x k) _ _ hlt
    · by_cases hgt : k.1 < q.1
      · exact spliceSiteIdx_of_gt (x k) _ _ hgt
      · have hqk : q = k := Fin.ext (by omega)
        rw [hqk]
        exact spliceSiteIdx_self k (x k) _ _

/-- Single-site unfolding `X(i_k; (i_{< k}, i_{> k}))` grouping mode `k` as row index and all
other modes `(< k, > k)` as column index. -/
def siteUnfolding {d : ℕ} {m : Fin d → ℕ} (X : ((q : Fin d) → Fin (m q)) → ℝ) (k : Fin d) :
    Matrix (Fin (m k))
      (((q : {q : Fin d // q.1 < k.1}) → Fin (m q.1)) ×
        ((q : {q : Fin d // k.1 < q.1}) → Fin (m q.1))) ℝ :=
  Matrix.of fun i uv ↦ X (spliceSiteIdx k i uv.1 uv.2)

/-- Definitional expansion of `siteUnfolding`. -/
theorem siteUnfolding_def {d : ℕ} {m : Fin d → ℕ}
    (X : ((q : Fin d) → Fin (m q)) → ℝ) (k : Fin d) :
    siteUnfolding X k = Matrix.of fun i uv ↦ X (spliceSiteIdx k i uv.1 uv.2) := by rfl

/-- Entrywise evaluation of `siteUnfolding`. -/
@[simp] theorem siteUnfolding_apply {d : ℕ} {m : Fin d → ℕ}
    (X : ((q : Fin d) → Fin (m q)) → ℝ) (k : Fin d) (i : Fin (m k))
    (u : (q : {q : Fin d // q.1 < k.1}) → Fin (m q.1))
    (v : (q : {q : Fin d // k.1 < q.1}) → Fin (m q.1)) :
    siteUnfolding X k i (u, v) = X (spliceSiteIdx k i u v) := by rfl

/-- Linearity of `siteUnfolding` with respect to subtraction. -/
theorem siteUnfolding_sub {d : ℕ} {m : Fin d → ℕ}
    (X Y : ((q : Fin d) → Fin (m q)) → ℝ) (k : Fin d) :
    siteUnfolding (X - Y) k = siteUnfolding X k - siteUnfolding Y k := by
  ext i uv; rfl

/-- Every single-site unfolding `siteUnfolding X k` preserves the TT Frobenius norm. -/
theorem frobenius_norm_siteUnfolding_eq_ttFrobNorm {d : ℕ} {m : Fin d → ℕ}
    (X : ((q : Fin d) → Fin (m q)) → ℝ) (k : Fin d) :
    ‖siteUnfolding X k‖ = ttFrobNorm X := by
  refine (sq_eq_sq₀ (norm_nonneg _) (ttFrobNorm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, ttFrobNorm_sq_eq_sum_sq]
  have hprod : (∑ i, ∑ uv, (siteUnfolding X k i uv) ^ 2) =
      ∑ p : Fin (m k) ×
          (((q : {q : Fin d // q.1 < k.1}) → Fin (m q.1)) ×
            ((q : {q : Fin d // k.1 < q.1}) → Fin (m q.1))),
        (X (spliceSiteIdxEquiv d m k p)) ^ 2 := by
    rw [Fintype.sum_prod_type]; rfl
  exact hprod.trans ((spliceSiteIdxEquiv d m k).sum_comp fun idx ↦ (X idx) ^ 2)

/-! ### 3. Relative Left-Invertibility and Hybrid Telescoping TT -/

/-- Left-invertible Frobenius norm lower bound: if `A.mulVec` is injective, then
`‖B‖ ≤ Matrix.spectralNorm A.pinv * ‖A * B‖`. -/
theorem frobenius_norm_le_spectralNorm_pinv_mul {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    {A : Matrix I J ℝ} (hA : Function.Injective A.mulVec) (B : Matrix J K ℝ) :
    ‖B‖ ≤ Matrix.spectralNorm A.pinv * ‖A * B‖ := by
  classical
  have hB : B = A.pinv * (A * B) := by
    rw [← Matrix.mul_assoc, pinv_mul_self_eq_one hA, Matrix.one_mul]
  conv_lhs => rw [hB]
  exact Matrix.frobenius_norm_mul_le_spectralNorm_mul A.pinv (A * B)

/-- Relative perturbation inequality for matrix multiplication against a left-invertible `A`:
`‖(Ahat - A) * B‖ ≤ ‖Ahat - A‖ * Matrix.spectralNorm A.pinv * ‖A * B‖`. -/
theorem frobenius_norm_diff_mul_le {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    {A Ahat : Matrix I J ℝ} (hA : Function.Injective A.mulVec) (B : Matrix J K ℝ) :
    ‖(Ahat - A) * B‖ ≤ ‖Ahat - A‖ * Matrix.spectralNorm A.pinv * ‖A * B‖ := by
  refine (frobenius_norm_mul_le (Ahat - A) B).trans ?_
  exact (mul_le_mul_of_nonneg_left (frobenius_norm_le_spectralNorm_pinv_mul hA B)
    (norm_nonneg _)).trans_eq (by ring)

/-- Hybrid interpolating TT decomposition using `Fhat.cores j` for `j < t` and `F.cores j` for
`t ≤ j`. -/
def hybridTT {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ) (t : ℕ) :
    TensorTrain.TTDecomposition d m r ℝ where
  cores j := if j.1 < t then Fhat.cores j else F.cores j

/-- Definitional expansion of `hybridTT`. -/
theorem hybridTT_def {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ) (t : ℕ) :
    hybridTT F Fhat t = ⟨fun j ↦ if j.1 < t then Fhat.cores j else F.cores j⟩ := by rfl

/-- At `t = 0`, `hybridTT F Fhat 0` equals `F`. -/
@[simp] theorem hybridTT_zero {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ) : hybridTT F Fhat 0 = F := by
  ext j α i β; simp [hybridTT]

/-- At `t = d`, `hybridTT F Fhat d` equals `Fhat`. -/
@[simp] theorem hybridTT_last {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ) : hybridTT F Fhat d = Fhat := by
  ext j α i β; simp [hybridTT]

/-- Environment matrix `D_{< k} ⊗ D_{> k}` surrounding site `k` in `hybridTT F Fhat k.1`, with
prefix cores from `Fhat` and suffix cores from `F`. -/
def hybridKronFactor {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d) :
    Matrix (Fin (r k.castSucc) × Fin (r k.succ))
      (((q : {q : Fin d // q.1 < k.1}) → Fin (m q.1)) ×
        ((q : {q : Fin d // k.1 < q.1}) → Fin (m q.1))) ℝ :=
  Matrix.of fun ⟨α, β⟩ ⟨u, v⟩ ↦
    (hybridTT F Fhat k.1).prefixSubMat k.1 k.2.le u ⟨0, NeZero.pos (r 0)⟩ α *
      ttSuffixSubMat F (k.1 + 1) k.2 v β ⟨0, NeZero.pos (r (Fin.last d))⟩

/-- Definitional expansion of `hybridKronFactor`. -/
theorem hybridKronFactor_def {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d) :
    hybridKronFactor F Fhat k = Matrix.of fun ⟨α, β⟩ ⟨u, v⟩ ↦
      (hybridTT F Fhat k.1).prefixSubMat k.1 k.2.le u ⟨0, NeZero.pos (r 0)⟩ α *
        ttSuffixSubMat F (k.1 + 1) k.2 v β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

/-- Entrywise evaluation of `hybridKronFactor`. -/
@[simp] theorem hybridKronFactor_apply {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d)
    (α : Fin (r k.castSucc)) (β : Fin (r k.succ))
    (u : (q : {q : Fin d // q.1 < k.1}) → Fin (m q.1))
    (v : (q : {q : Fin d // k.1 < q.1}) → Fin (m q.1)) :
    hybridKronFactor F Fhat k (α, β) (u, v) =
      (hybridTT F Fhat k.1).prefixSubMat k.1 k.2.le u ⟨0, NeZero.pos (r 0)⟩ α *
        ttSuffixSubMat F (k.1 + 1) k.2 v β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

/-- Unperturbed environment matrix `D_{< k} ⊗ D_{> k}` surrounding site `k` of `F`. -/
def baseKronFactor {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (F : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d) :
    Matrix (Fin (r k.castSucc) × Fin (r k.succ))
      (((q : {q : Fin d // q.1 < k.1}) → Fin (m q.1)) ×
        ((q : {q : Fin d // k.1 < q.1}) → Fin (m q.1))) ℝ :=
  hybridKronFactor F F k

/-- Definitional expansion of `baseKronFactor`. -/
theorem baseKronFactor_def {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (F : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d) :
    baseKronFactor F k = hybridKronFactor F F k := by rfl

private lemma siteUnfolding_eval_of_cores_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T F Fhat : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d)
    (hpre : ∀ q : Fin d, q.1 < k.1 → T.cores q = (hybridTT F Fhat k.1).cores q)
    (hsuf : ∀ q : Fin d, k.1 + 1 ≤ q.1 → T.cores q = F.cores q) :
    siteUnfolding T.eval k = corePhysMat (T.cores k) * hybridKronFactor F Fhat k := by
  ext i ⟨u, v⟩
  rw [siteUnfolding_apply, T.eval_eq_sum_prefix_slice_suffix k, Matrix.mul_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hpref : T.prefixMat k.1 k.2.le (spliceSiteIdx k i u v) =
      (hybridTT F Fhat k.1).prefixSubMat k.1 k.2.le u := by
    rw [← prefixSubMat_eq_prefixMat, prefixSubMat_congr_cores k.1 k.2.le hpre]
    congr 1; funext ⟨q, hq⟩; exact spliceSiteIdx_of_lt i u v hq
  have hsuff : T.suffixMat (k.1 + 1) k.2 (spliceSiteIdx k i u v) =
      ttSuffixSubMat F (k.1 + 1) k.2 v := by
    rw [← ttSuffixSubMat_eq_suffixMat, ttSuffixSubMat_congr_cores (k.1 + 1) k.2 hsuf]
    congr 1; funext ⟨q, hq⟩; exact spliceSiteIdx_of_gt i u v hq
  rw [hpref, hsuff, spliceSiteIdx_self, corePhysMat_apply, hybridKronFactor_apply]
  ring

/-- Site-`k` unfolding identity for the `k`-th telescoping difference `D_{k+1} - D_k`. -/
theorem siteUnfolding_hybridTT_sub_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d) :
    siteUnfolding ((hybridTT F Fhat (k.1 + 1)).eval - (hybridTT F Fhat k.1).eval) k =
      corePhysMat (Fhat.cores k - F.cores k) * hybridKronFactor F Fhat k := by
  have h1 : siteUnfolding (hybridTT F Fhat (k.1 + 1)).eval k =
      corePhysMat (Fhat.cores k) * hybridKronFactor F Fhat k := by
    have h := siteUnfolding_eval_of_cores_eq (hybridTT F Fhat (k.1 + 1)) F Fhat k
      (fun q hq ↦ by
        dsimp only [hybridTT]
        rw [ite_eq_left (Nat.lt_succ_of_lt hq), ite_eq_left hq])
      (fun q hq ↦ by
        dsimp only [hybridTT]
        rw [ite_eq_right (by omega)])
    have hk : (hybridTT F Fhat (k.1 + 1)).cores k = Fhat.cores k := by
      dsimp only [hybridTT]
      rw [ite_eq_left (Nat.lt_succ_self k.1)]
    rwa [hk] at h
  have h2 : siteUnfolding (hybridTT F Fhat k.1).eval k =
      corePhysMat (F.cores k) * hybridKronFactor F Fhat k := by
    have h := siteUnfolding_eval_of_cores_eq (hybridTT F Fhat k.1) F Fhat k
      (fun _ _ ↦ rfl)
      (fun q hq ↦ by
        dsimp only [hybridTT]
        rw [ite_eq_right (by omega)])
    have hk : (hybridTT F Fhat k.1).cores k = F.cores k := by
      dsimp only [hybridTT]
      rw [ite_eq_right (Nat.lt_irrefl k.1)]
    rwa [hk] at h
  rw [siteUnfolding_sub, h1, h2, corePhysMat_sub, Matrix.sub_mul]

/-- Site-`k` unfolding identity for the cumulative error `D_k - D`. -/
theorem siteUnfolding_hybridTT_castSucc_sub_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d) :
    siteUnfolding ((hybridTT F Fhat k.1).eval - F.eval) k =
      corePhysMat (F.cores k) * (hybridKronFactor F Fhat k - baseKronFactor F k) := by
  have h1 : siteUnfolding (hybridTT F Fhat k.1).eval k =
      corePhysMat (F.cores k) * hybridKronFactor F Fhat k := by
    have h := siteUnfolding_eval_of_cores_eq (hybridTT F Fhat k.1) F Fhat k
      (fun _ _ ↦ rfl)
      (fun q hq ↦ by
        dsimp only [hybridTT]
        rw [ite_eq_right (by omega)])
    have hk : (hybridTT F Fhat k.1).cores k = F.cores k := by
      dsimp only [hybridTT]
      rw [ite_eq_right (Nat.lt_irrefl k.1)]
    rwa [hk] at h
  have h2 : siteUnfolding F.eval k = corePhysMat (F.cores k) * baseKronFactor F k :=
    siteUnfolding_eval_of_cores_eq F F F k
      (fun _ _ ↦ by dsimp only [hybridTT]; rw [ite_self]) (fun _ _ ↦ rfl)
  rw [siteUnfolding_sub, h1, h2, baseKronFactor_def, Matrix.mul_sub]

/-- Site-`k` unfolding identity
`F(i_k; i_{\neq k}) = F_k(i_k; (α_{k-1}, α_k)) (D_{< k} ⊗ D_{> k})`. -/
theorem siteUnfolding_eval_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (F : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d) :
    siteUnfolding F.eval k = corePhysMat (F.cores k) * baseKronFactor F k :=
  siteUnfolding_eval_of_cores_eq F F F k
    (fun _ _ ↦ by dsimp only [hybridTT]; rw [ite_self]) (fun _ _ ↦ rfl)

/-- Single-step Frobenius bound for the `k`-th telescoping increment `D_{k+1} - D_k`. -/
theorem ttFrobNorm_hybridTT_step_le {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {F Fhat : TensorTrain.TTDecomposition d m r ℝ} (k : Fin d)
    (hfull : Function.Injective (corePhysMat (F.cores k)).mulVec) :
    ttFrobNorm ((hybridTT F Fhat (k.1 + 1)).eval - (hybridTT F Fhat k.1).eval) ≤
      ‖corePhysMat (Fhat.cores k - F.cores k)‖ *
        Matrix.spectralNorm (corePhysMat (F.cores k)).pinv *
        (ttFrobNorm ((hybridTT F Fhat k.1).eval - F.eval) + ttFrobNorm F.eval) := by
  rw [← frobenius_norm_siteUnfolding_eq_ttFrobNorm _ k, siteUnfolding_hybridTT_sub_eq]
  have hsplit : corePhysMat (Fhat.cores k - F.cores k) * hybridKronFactor F Fhat k =
      corePhysMat (Fhat.cores k - F.cores k) *
        (hybridKronFactor F Fhat k - baseKronFactor F k) +
      corePhysMat (Fhat.cores k - F.cores k) * baseKronFactor F k := by
    rw [← Matrix.mul_add, sub_add_cancel]
  rw [hsplit]
  have h1 := frobenius_norm_diff_mul_le (A := corePhysMat (F.cores k))
    (Ahat := corePhysMat (Fhat.cores k)) hfull (hybridKronFactor F Fhat k - baseKronFactor F k)
  have h2 := frobenius_norm_diff_mul_le (A := corePhysMat (F.cores k))
    (Ahat := corePhysMat (Fhat.cores k)) hfull (baseKronFactor F k)
  rw [← corePhysMat_sub, ← siteUnfolding_hybridTT_castSucc_sub_eq F Fhat k,
    frobenius_norm_siteUnfolding_eq_ttFrobNorm] at h1
  rw [← corePhysMat_sub, ← siteUnfolding_eval_eq F k,
    frobenius_norm_siteUnfolding_eq_ttFrobNorm] at h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-! ### 4. Core Conditioning Constant and Global TT Perturbation Bound -/

/-- Worst-case pseudoinverse spectral norm `c_F := max_{k} ‖F_k(i_k; (α_{k-1}, α_k))⁺‖_2` across
all tensor-train cores `k : Fin d` (`0` when `d = 0`). -/
noncomputable def ttCoreCondConst {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (F : TensorTrain.TTDecomposition d m r ℝ) : ℝ :=
  if h : 1 ≤ d then
    (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      fun k ↦ Matrix.spectralNorm (corePhysMat (F.cores k)).pinv
  else 0

/-- Definitional expansion of `ttCoreCondConst`. -/
theorem ttCoreCondConst_def {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (F : TensorTrain.TTDecomposition d m r ℝ) :
    ttCoreCondConst F =
      if h : 1 ≤ d then
        (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
          fun k ↦ Matrix.spectralNorm (corePhysMat (F.cores k)).pinv
      else 0 := by rfl

/-- `ttCoreCondConst F` is always nonnegative. -/
theorem ttCoreCondConst_nonneg {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (F : TensorTrain.TTDecomposition d m r ℝ) : 0 ≤ ttCoreCondConst F := by
  rw [ttCoreCondConst_def]
  split_ifs with h
  · exact (Matrix.spectralNorm_nonneg _).trans
      (Finset.le_sup' (fun k : Fin d ↦ Matrix.spectralNorm (corePhysMat (F.cores k)).pinv)
        (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every core's pseudoinverse spectral norm is bounded by `ttCoreCondConst F`. -/
theorem le_ttCoreCondConst {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (F : TensorTrain.TTDecomposition d m r ℝ) (k : Fin d) :
    Matrix.spectralNorm (corePhysMat (F.cores k)).pinv ≤ ttCoreCondConst F := by
  have hd : 1 ≤ d := by have := k.2; omega
  rw [ttCoreCondConst_def, dite_eq_left hd]
  exact Finset.le_sup' (fun j : Fin d ↦ Matrix.spectralNorm (corePhysMat (F.cores j)).pinv)
    (Finset.mem_univ k)

/-- Three-case characterization of `ttCoreCondConst F` matching the explicit boundary
unfoldings `F_1(i_1; α_1)` and `F_d(i_d; α_{d-1})` when `2 ≤ d`. -/
theorem ttCoreCondConst_eq_max_three_case {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 2 ≤ d) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (F : TensorTrain.TTDecomposition d m r ℝ) :
    ttCoreCondConst F =
      max (Matrix.spectralNorm (coreFirstMat hr0 (F.cores ⟨0, by omega⟩)).pinv)
        (max (Matrix.spectralNorm (coreLastMat
            (show r (⟨d - 1, by omega⟩ : Fin d).succ = 1 from
              (congr_arg r (Fin.ext (by simp; omega))).trans hrd)
            (F.cores ⟨d - 1, by omega⟩)).pinv)
          ((Finset.univ : Finset (Fin d)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            fun k ↦ if 0 < k.1 ∧ k.1 < d - 1 then
              Matrix.spectralNorm (corePhysMat (F.cores k)).pinv else 0)) := by
  have h1 : 1 ≤ d := by omega
  let k0 : Fin d := ⟨0, h1⟩
  let kd : Fin d := ⟨d - 1, by omega⟩
  rw [ttCoreCondConst_def, dite_eq_left h1]
  have h0eq : Matrix.spectralNorm (coreFirstMat hr0 (F.cores ⟨0, by omega⟩)).pinv =
      Matrix.spectralNorm (corePhysMat (F.cores k0)).pinv :=
    (spectralNorm_pinv_corePhysMat_eq_coreFirstMat hr0 _).symm
  have hdeq : Matrix.spectralNorm (coreLastMat
        (show r (⟨d - 1, by omega⟩ : Fin d).succ = 1 from
          (congr_arg r (Fin.ext (by simp; omega))).trans hrd)
        (F.cores ⟨d - 1, by omega⟩)).pinv =
      Matrix.spectralNorm (corePhysMat (F.cores kd)).pinv :=
    (spectralNorm_pinv_corePhysMat_eq_coreLastMat _ _).symm
  rw [h0eq, hdeq]
  let S : ℝ := (Finset.univ : Finset (Fin d)).sup' ⟨k0, Finset.mem_univ _⟩
    fun j ↦ Matrix.spectralNorm (corePhysMat (F.cores j)).pinv
  have hsup : ∀ j : Fin d, Matrix.spectralNorm (corePhysMat (F.cores j)).pinv ≤ S := fun j ↦
    Finset.le_sup' (fun q : Fin d ↦ Matrix.spectralNorm (corePhysMat (F.cores q)).pinv)
      (Finset.mem_univ j)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    by_cases hk0 : k.1 = 0
    · have hkeq : k = k0 := Fin.ext hk0
      rw [hkeq]
      exact le_max_left _ _
    · by_cases hkd : k.1 = d - 1
      · have hkeq : k = kd := Fin.ext hkd
        rw [hkeq]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · have hmid : 0 < k.1 ∧ k.1 < d - 1 := ⟨Nat.pos_of_ne_zero hk0, by have := k.2; omega⟩
        refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
        have hle := Finset.le_sup' (fun j : Fin d ↦ if 0 < j.1 ∧ j.1 < d - 1 then
            Matrix.spectralNorm (corePhysMat (F.cores j)).pinv else 0) (Finset.mem_univ k)
        rwa [ite_eq_left hmid] at hle
  · refine max_le (hsup k0) (max_le (hsup kd) (Finset.sup'_le _ _ fun k _ ↦ ?_))
    split_ifs
    · exact hsup k
    · exact (Matrix.spectralNorm_nonneg _).trans (hsup k)

/-- Under `1 ≤ d`, nonzero bond dimensions, and left-invertible cores, `ttCoreCondConst F > 0`. -/
theorem ttCoreCondConst_pos {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) [∀ c, NeZero (r c)] (F : TensorTrain.TTDecomposition d m r ℝ)
    (hfull : ∀ k : Fin d, Function.Injective (corePhysMat (F.cores k)).mulVec) :
    0 < ttCoreCondConst F := by
  let k0 : Fin d := ⟨0, hd⟩
  have hinv := pinv_mul_self_eq_one (hfull k0)
  have hne : (corePhysMat (F.cores k0)).pinv ≠ 0 := fun h0 ↦ by
    have hmul0 : (0 : Matrix (Fin (r k0.castSucc) × Fin (r k0.succ)) (Fin (m k0)) ℝ) *
        corePhysMat (F.cores k0) = 0 := Matrix.zero_mul _
    rw [h0, hmul0] at hinv
    have h10 := congr_fun (congr_fun hinv (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩))
      (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)
    simp at h10
  have hpos : 0 < Matrix.spectralNorm (corePhysMat (F.cores k0)).pinv :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
      (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff _).mp hne))
  exact lt_of_lt_of_le hpos (le_ttCoreCondConst F k0)

/-- Elementary convexity bound `exp x ≤ 1 + 2 * x` on `[0, 1]`. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

private def ttRightBlockMat {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r (Fin.last d))] (T : TensorTrain.TTDecomposition d m r ℝ) (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ((q : {q : Fin d // k ≤ q.1}) → Fin (m q.1)) ℝ :=
  Matrix.of fun α v ↦ ttSuffixSubMat T k hk v α ⟨0, NeZero.pos (r (Fin.last d))⟩

private lemma ttFrobNorm_rightBlockMat_last {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r (Fin.last d))] (hrd : r (Fin.last d) = 1)
    (F : TensorTrain.TTDecomposition d m r ℝ) :
    ‖ttRightBlockMat F d le_rfl‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, one_pow]
  have hIsEmpty : IsEmpty {q : Fin d // d ≤ q.1} := ⟨fun ⟨q, hq⟩ ↦ Nat.not_lt_of_ge hq q.2⟩
  have hrd' : r ⟨d, Nat.lt_succ_self d⟩ = 1 := hrd
  rw [← (finCongr hrd').symm.sum_comp, Fin.sum_univ_one, Fintype.sum_unique]
  simp [ttRightBlockMat, ttSuffixSubMat_last, Matrix.one_apply, Fin.ext_iff]

private lemma ttFrobNorm_rightBlockMat_zero {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (F : TensorTrain.TTDecomposition d m r ℝ) :
    ‖ttRightBlockMat F 0 (Nat.zero_le d)‖ = ttFrobNorm F.eval := by
  refine (sq_eq_sq₀ (norm_nonneg _) (ttFrobNorm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, ttFrobNorm_sq_eq_sum_sq]
  have hr0' : r ⟨0, Nat.zero_lt_succ d⟩ = 1 := hr0
  rw [← (finCongr hr0').symm.sum_comp, Fin.sum_univ_one]
  let e : ((q : {q : Fin d // 0 ≤ q.1}) → Fin (m q.1)) ≃ ((q : Fin d) → Fin (m q)) :=
    { toFun := fun v q ↦ v ⟨q, Nat.zero_le q.1⟩
      invFun := fun i q ↦ i q.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum : (∑ v, (ttRightBlockMat F 0 (Nat.zero_le d) ((finCongr hr0').symm 0) v) ^ 2) =
      ∑ v, (F.eval (e v)) ^ 2 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hev : F.eval (e v) = ttRightBlockMat F 0 (Nat.zero_le d) ((finCongr hr0').symm 0) v := by
      rw [F.eval_eq_prefixMat_mul_suffixMat 0 (Nat.zero_le d),
        TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul, ← ttSuffixSubMat_eq_suffixMat]
      dsimp only [ttRightBlockMat, Matrix.of_apply]
      congr 2
    rw [hev]
  exact hsum.trans (e.sum_comp fun i ↦ (F.eval i) ^ 2)

private lemma ttFrobNorm_rightBlockMat_succ_le {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [∀ c, NeZero (r c)] (F : TensorTrain.TTDecomposition d m r ℝ)
    (hfull : ∀ k : Fin d, Function.Injective (corePhysMat (F.cores k)).mulVec)
    (k : ℕ) (hk : k < d) :
    ‖ttRightBlockMat F (k + 1) hk‖ ≤ ttCoreCondConst F * ‖ttRightBlockMat F k hk.le‖ := by
  let pk : Fin d := ⟨k, hk⟩
  let B : Matrix (Fin (r pk.castSucc) × Fin (r pk.succ))
      (Fin (r pk.castSucc) × ((q : {q : Fin d // k + 1 ≤ q.1}) → Fin (m q.1))) ℝ :=
    Matrix.of fun ⟨α, β⟩ ⟨α₀, v'⟩ ↦
      if α = α₀ then ttRightBlockMat F (k + 1) hk β v' else 0
  have hB_norm : ‖ttRightBlockMat F (k + 1) hk‖ ≤ ‖B‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hBsq : ‖B‖ ^ 2 = (r pk.castSucc : ℝ) * ‖ttRightBlockMat F (k + 1) hk‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp only [B, Matrix.of_apply, Fintype.sum_prod_type]
      have h1 : ∀ α : Fin (r pk.castSucc),
          ∑ β : Fin (r pk.succ), ∑ α₀ : Fin (r pk.castSucc),
            ∑ v' : (q : {q : Fin d // k + 1 ≤ q.1}) → Fin (m q.1),
              (if α = α₀ then ttRightBlockMat F (k + 1) hk β v' else 0) ^ 2 =
          ‖ttRightBlockMat F (k + 1) hk‖ ^ 2 := fun α ↦ by
        rw [frobenius_norm_sq_eq_sum_sq]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_eq_single α
          (fun α₀ _ hne ↦ Finset.sum_eq_zero fun v' _ ↦ by simp [Ne.symm hne])
          (fun h ↦ False.elim (h (Finset.mem_univ α)))]
        simp
      have hsum : (∑ α : Fin (r pk.castSucc), ∑ β : Fin (r pk.succ),
            ∑ α₀ : Fin (r pk.castSucc),
              ∑ v' : (q : {q : Fin d // k + 1 ≤ q.1}) → Fin (m q.1),
                (if α = α₀ then ttRightBlockMat F (k + 1) hk β v' else 0) ^ 2) =
          ∑ _α : Fin (r pk.castSucc), ‖ttRightBlockMat F (k + 1) hk‖ ^ 2 :=
        Finset.sum_congr rfl fun α _ ↦ h1 α
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hBsq]
    have hr_ge : (1 : ℝ) ≤ (r pk.castSucc : ℝ) := by exact_mod_cast NeZero.pos (r pk.castSucc)
    exact le_mul_of_one_le_left (sq_nonneg _) hr_ge
  have hAB : ‖corePhysMat (F.cores pk) * B‖ = ‖ttRightBlockMat F k hk.le‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    let eStep : (Fin (m pk) × ((q : {q : Fin d // k + 1 ≤ q.1}) → Fin (m q.1))) ≃
        ((q : {q : Fin d // k ≤ q.1}) → Fin (m q.1)) :=
      { toFun := fun sv q ↦ if hgt : k + 1 ≤ q.1.1 then sv.2 ⟨q.1, hgt⟩
          else Fin.cast (congr_arg m (Fin.ext (by change k = q.1.1; have := q.2; omega))) sv.1
        invFun := fun v ↦ (v ⟨pk, le_rfl⟩, fun q ↦ v ⟨q.1, Nat.le_of_succ_le q.2⟩)
        left_inv := fun ⟨s, v⟩ ↦ Prod.ext (by simp [pk]) (funext fun ⟨q, hq⟩ ↦ dite_eq_left hq)
        right_inv := fun v ↦ funext fun ⟨q, hq⟩ ↦ by
          dsimp only; by_cases hgt : k + 1 ≤ q.1
          · exact dite_eq_left hgt
          · rw [dite_eq_right hgt]; obtain rfl : pk = q := Fin.ext (by dsimp [pk]; omega); rfl }
    have hsplit : (∑ i : Fin (m pk), ∑ j : Fin (r pk.castSucc) ×
            ((q : {q : Fin d // k + 1 ≤ q.1}) → Fin (m q.1)),
          ((corePhysMat (F.cores pk) * B) i j) ^ 2) =
        ∑ α₀ : Fin (r pk.castSucc), ∑ p : Fin (m pk) ×
            ((q : {q : Fin d // k + 1 ≤ q.1}) → Fin (m q.1)),
          ((corePhysMat (F.cores pk) * B) p.1 (α₀, p.2)) ^ 2 := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [hsplit]
    refine Finset.sum_congr rfl fun α₀ _ ↦ ?_
    refine (Finset.sum_congr rfl fun ⟨i, v'⟩ _ ↦ ?_).trans
      (eStep.sum_comp fun v ↦ (ttRightBlockMat F k hk.le α₀ v) ^ 2)
    congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hmul_eq : ∑ α : Fin (r pk.castSucc), ∑ β : Fin (r pk.succ),
        corePhysMat (F.cores pk) i (α, β) * B (α, β) (α₀, v') =
        ∑ β : Fin (r pk.succ), F.cores pk α₀ i β * ttRightBlockMat F (k + 1) hk β v' := by
      rw [Finset.sum_eq_single α₀
        (fun α _ hne ↦ Finset.sum_eq_zero fun β _ ↦ by simp [B, hne])
        (fun h ↦ False.elim (h (Finset.mem_univ α₀)))]
      simp [B]
    rw [hmul_eq]
    dsimp only [ttRightBlockMat, Matrix.of_apply]
    rw [ttSuffixSubMat_eq_slice_mul F k hk, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun β _ ↦ congr_arg₂ (· * ·) ?_ ?_
    · simp only [TensorTrain.TTDecomposition.slice_apply, eStep, Equiv.coe_fn_mk]
      rw [dite_eq_right (Nat.not_succ_le_self k)]
      rfl
    · congr 1; funext ⟨q, hq⟩; dsimp only [eStep, Equiv.coe_fn_mk]; rw [dite_eq_left hq]
  calc ‖ttRightBlockMat F (k + 1) hk‖ ≤ ‖B‖ := hB_norm
    _ ≤ Matrix.spectralNorm (corePhysMat (F.cores pk)).pinv * ‖corePhysMat (F.cores pk) * B‖ :=
      frobenius_norm_le_spectralNorm_pinv_mul (hfull pk) B
    _ ≤ ttCoreCondConst F * ‖ttRightBlockMat F k hk.le‖ := by
      rw [hAB]
      exact mul_le_mul_of_nonneg_right (le_ttCoreCondConst F pk) (norm_nonneg _)

private lemma one_le_ttCoreCondConst_pow_mul_ttFrobNorm {d : ℕ} {m : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [∀ c, NeZero (r c)] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (F : TensorTrain.TTDecomposition d m r ℝ)
    (hfull : ∀ k : Fin d, Function.Injective (corePhysMat (F.cores k)).mulVec) :
    1 ≤ (ttCoreCondConst F) ^ d * ttFrobNorm F.eval := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ d),
      1 ≤ (ttCoreCondConst F) ^ (d - k) * ‖ttRightBlockMat F k hk‖ := by
    intro k hk
    generalize hs : d - k = s
    induction s generalizing k with
    | zero =>
      have hkd : k = d := by omega
      subst hkd
      rw [pow_zero, one_mul, ttFrobNorm_rightBlockMat_last hrd]
    | succ s ih =>
      have hlt : k < d := by omega
      have h1 := ih (k + 1) hlt (by omega)
      have h2 := ttFrobNorm_rightBlockMat_succ_le F hfull k hlt
      rw [pow_succ, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (ttCoreCondConst_nonneg F) _))
  have h0 := hstep 0 (Nat.zero_le d)
  rwa [Nat.sub_zero, ttFrobNorm_rightBlockMat_zero hr0] at h0

/-- Every TT decomposition with `1 ≤ d`, unit boundary ranks, nonzero interior ranks, and
left-invertible core unfoldings has strictly positive Frobenius norm `0 < ttFrobNorm F.eval`. -/
theorem ttFrobNorm_pos_of_injective {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) [∀ c, NeZero (r c)] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (F : TensorTrain.TTDecomposition d m r ℝ)
    (hfull : ∀ k : Fin d, Function.Injective (corePhysMat (F.cores k)).mulVec) :
    0 < ttFrobNorm F.eval := by
  have _ := hd
  have h1 := one_le_ttCoreCondConst_pow_mul_ttFrobNorm hr0 hrd F hfull
  by_contra hle
  push Not at hle
  have h0 : ttFrobNorm F.eval = 0 := le_antisymm hle (ttFrobNorm_nonneg _)
  rw [h0, mul_zero] at h1
  linarith

/-- Lower bound `(ttFrobNorm F.eval)⁻¹ ≤ (ttCoreCondConst F) ^ d` from core left-invertibility. -/
theorem inv_ttFrobNorm_le_ttCoreCondConst_pow {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) [∀ c, NeZero (r c)] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (F : TensorTrain.TTDecomposition d m r ℝ)
    (hfull : ∀ k : Fin d, Function.Injective (corePhysMat (F.cores k)).mulVec) :
    (ttFrobNorm F.eval)⁻¹ ≤ (ttCoreCondConst F) ^ d := by
  have hpos := ttFrobNorm_pos_of_injective hd hr0 hrd F hfull
  exact (inv_le_iff_one_le_mul₀' hpos).mpr
    ((one_le_ttCoreCondConst_pow_mul_ttFrobNorm hr0 hrd F hfull).trans_eq (mul_comm _ _))

private lemma ttFrobNorm_sum_range_le {d : ℕ} {m : Fin d → ℕ}
    (g : ℕ → ((q : Fin d) → Fin (m q)) → ℝ) (k : ℕ) :
    ttFrobNorm (∑ l ∈ Finset.range k, g l) ≤ ∑ l ∈ Finset.range k, ttFrobNorm (g l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ttFrobNorm_add_le _ _).trans (add_le_add ih le_rfl)

private lemma mul_sum_range_add_one (t : ℝ) (k : ℕ) :
    t * (∑ l ∈ Finset.range k, (1 + t) ^ l) + 1 = (1 + t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm (t * (1 + t) ^ k) 1, ← add_assoc, ih,
      pow_succ]
    ring

/-- **Global TT perturbation bound** (multiplicative form):
under corewise Frobenius errors `‖F_k - \hat{F}_k‖_F ≤ ε` and `d * c_F * ε ≤ 1`,
`‖F - \hat{F}‖_F ≤ 2 * d * c_F * ε * ‖F‖_F`. -/
theorem tt_perturbation_bound_mul {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ)
    (hfull : ∀ k : Fin d, Function.Injective (corePhysMat (F.cores k)).mulVec)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hF_err : ∀ k : Fin d, ‖corePhysMat (F.cores k - Fhat.cores k)‖ ≤ ε)
    (hcF_ε : (d : ℝ) * ttCoreCondConst F * ε ≤ 1) :
    ttFrobNorm (F.eval - Fhat.eval) ≤
      2 * (d : ℝ) * ttCoreCondConst F * ε * ttFrobNorm F.eval := by
  let b : ℕ → ℝ := fun k ↦
    if hk : k < d then
      ttFrobNorm ((hybridTT F Fhat (k + 1)).eval - (hybridTT F Fhat k).eval)
    else 0
  have hprefix_le : ∀ k, ttFrobNorm ((hybridTT F Fhat k).eval - F.eval) ≤
      ∑ l ∈ Finset.range k, b l := fun k ↦ by
    have htele : (hybridTT F Fhat k).eval - F.eval =
        ∑ l ∈ Finset.range k, ((hybridTT F Fhat (l + 1)).eval - (hybridTT F Fhat l).eval) := by
      rw [Finset.sum_range_sub (fun l ↦ (hybridTT F Fhat l).eval), hybridTT_zero]
    rw [htele]
    refine (ttFrobNorm_sum_range_le _ k).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    dsimp only [b]; split_ifs with hld
    · exact le_rfl
    · have hl1 : hybridTT F Fhat (l + 1) = Fhat := by
        ext j α i β
        dsimp only [hybridTT]
        rw [ite_eq_left (by omega)]
      have hl0 : hybridTT F Fhat l = Fhat := by
        ext j α i β
        dsimp only [hybridTT]
        rw [ite_eq_left (by omega)]
      rw [hl1, hl0, sub_self, ttFrobNorm_zero]
  let t : ℝ := ttCoreCondConst F * ε
  have ht0 : 0 ≤ t := mul_nonneg (ttCoreCondConst_nonneg F) hε0
  have hb_step : ∀ k (hk : k < d), b k ≤ t * (∑ l ∈ Finset.range k, b l + ttFrobNorm F.eval) := by
    intro k hk
    dsimp only [b]; rw [dite_eq_left hk]
    have hst := ttFrobNorm_hybridTT_step_le (F := F) (Fhat := Fhat) ⟨k, hk⟩ (hfull ⟨k, hk⟩)
    have hnorm_err : ‖corePhysMat (Fhat.cores ⟨k, hk⟩ - F.cores ⟨k, hk⟩)‖ ≤ ε := by
      have hneg : corePhysMat (Fhat.cores ⟨k, hk⟩ - F.cores ⟨k, hk⟩) =
          -corePhysMat (F.cores ⟨k, hk⟩ - Fhat.cores ⟨k, hk⟩) := by
        rw [← corePhysMat_neg, neg_sub]
      rw [hneg, norm_neg]
      exact hF_err ⟨k, hk⟩
    have hcond := le_ttCoreCondConst F ⟨k, hk⟩
    have hcoef : ‖corePhysMat (Fhat.cores ⟨k, hk⟩ - F.cores ⟨k, hk⟩)‖ *
        Matrix.spectralNorm (corePhysMat (F.cores ⟨k, hk⟩)).pinv ≤ t :=
      mul_le_mul hnorm_err hcond (Matrix.spectralNorm_nonneg _) hε0 |>.trans_eq (mul_comm _ _)
    refine hst.trans ?_
    exact mul_le_mul hcoef (add_le_add (hprefix_le k) le_rfl)
      (add_nonneg (ttFrobNorm_nonneg _) (ttFrobNorm_nonneg _)) ht0
  have hb_ind : ∀ k, k < d → b k ≤ t * (1 + t) ^ k * ttFrobNorm F.eval := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hsum : ∑ l ∈ Finset.range k, b l ≤
          ∑ l ∈ Finset.range k, t * (1 + t) ^ l * ttFrobNorm F.eval :=
        Finset.sum_le_sum fun l hl ↦ ih l (Finset.mem_range.mp hl)
          (lt_trans (Finset.mem_range.mp hl) hk)
      have hsum_eq : ∑ l ∈ Finset.range k, t * (1 + t) ^ l * ttFrobNorm F.eval +
          ttFrobNorm F.eval = (1 + t) ^ k * ttFrobNorm F.eval := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← add_one_mul, mul_sum_range_add_one]
      refine (hb_step k hk).trans ?_
      exact (mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl) ht0).trans_eq
        (by rw [hsum_eq]; ring)
  have hdiff_le : ttFrobNorm (F.eval - Fhat.eval) ≤ ((1 + t) ^ d - 1) * ttFrobNorm F.eval := by
    rw [ttFrobNorm_sub_rev, ← hybridTT_last F Fhat]
    refine (hprefix_le d).trans ?_
    refine (Finset.sum_le_sum fun k hk ↦ hb_ind k (Finset.mem_range.mp hk)).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    linarith [mul_sum_range_add_one t d]
  have hexp_bound : (1 + t) ^ d - 1 ≤ 2 * (d : ℝ) * t := by
    have h1 : (1 + t) ^ d ≤ Real.exp ((d : ℝ) * t) := by
      calc (1 + t) ^ d ≤ (Real.exp t) ^ d :=
            pow_le_pow_left₀ (by linarith) (add_comm t 1 ▸ Real.add_one_le_exp t) d
        _ = Real.exp ((d : ℝ) * t) := by rw [← Real.exp_nat_mul, mul_comm]
    have h2 : Real.exp ((d : ℝ) * t) ≤ 1 + 2 * ((d : ℝ) * t) :=
      exp_le_one_add_two_mul (mul_nonneg (Nat.cast_nonneg d) ht0)
        (by simpa [t, mul_assoc] using hcF_ε)
    linarith
  exact hdiff_le.trans ((mul_le_mul_of_nonneg_right hexp_bound (ttFrobNorm_nonneg _)).trans_eq
    (by simp only [t]; ring))

/-- **Global TT perturbation bound**:
under `1 ≤ d`, unit boundary ranks, nonzero interior ranks, left-invertible core unfoldings,
corewise Frobenius errors `‖F_k - \hat{F}_k‖_F ≤ ε`, and `d * c_F * ε ≤ 1`,
`‖F - \hat{F}‖_F / ‖F‖_F ≤ 2 * d * c_F * ε`. -/
theorem tt_perturbation_bound {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) [∀ c, NeZero (r c)]
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ)
    (hfull : ∀ k : Fin d, Function.Injective (corePhysMat (F.cores k)).mulVec)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hF_err : ∀ k : Fin d, ‖corePhysMat (F.cores k - Fhat.cores k)‖ ≤ ε)
    (hcF_ε : (d : ℝ) * ttCoreCondConst F * ε ≤ 1) :
    ttFrobNorm (F.eval - Fhat.eval) / ttFrobNorm F.eval ≤
      2 * (d : ℝ) * ttCoreCondConst F * ε :=
  (div_le_iff₀ (ttFrobNorm_pos_of_injective hd hr0 hrd F hfull)).mpr
    (tt_perturbation_bound_mul F Fhat hfull hε0 hF_err hcF_ε)

/-- **Global TT perturbation bound under explicit 3-case rank conditions** (`2 ≤ d`), matching
items 1–3 of `\label{lemma: perturbational bound for TT}` (`sn-article.tex:771-788`). -/
theorem tt_perturbation_bound_of_rank_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 2 ≤ d) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) [∀ c, NeZero (r c)]
    (F Fhat : TensorTrain.TTDecomposition d m r ℝ)
    (hrank0 : r ⟨1, by omega⟩ ≤ m ⟨0, by omega⟩ ∧
      (coreFirstMat hr0 (F.cores ⟨0, by omega⟩)).rank = r ⟨1, by omega⟩)
    (hrank_mid : ∀ k : Fin d, 0 < k.1 → k.1 < d - 1 →
      r k.castSucc * r k.succ ≤ m k ∧
      (corePhysMat (F.cores k)).rank = r k.castSucc * r k.succ)
    (hrank_last : r ⟨d - 1, by omega⟩ ≤ m ⟨d - 1, by omega⟩ ∧
      (coreLastMat
        (show r (⟨d - 1, by omega⟩ : Fin d).succ = 1 from
          (congr_arg r (Fin.ext (by simp; omega))).trans hrd)
        (F.cores ⟨d - 1, by omega⟩)).rank = r ⟨d - 1, by omega⟩)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hF_err : ∀ k : Fin d, ‖corePhysMat (F.cores k - Fhat.cores k)‖ ≤ ε)
    (hcF_ε : (d : ℝ) * ttCoreCondConst F * ε ≤ 1) :
    ttFrobNorm (F.eval - Fhat.eval) / ttFrobNorm F.eval ≤
      2 * (d : ℝ) * ttCoreCondConst F * ε := by
  have hfull : ∀ k : Fin d, Function.Injective (corePhysMat (F.cores k)).mulVec := by
    intro k
    by_cases hk0 : k.1 = 0
    · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hkeq]
      refine (corePhysMat_zero_injective_iff (by omega) hr0 F).mpr ?_
      rw [mulVec_injective_iff_rank_eq_card, Fintype.card_fin]
      exact hrank0.2
    · by_cases hkd : k.1 = d - 1
      · have hkeq : k = ⟨d - 1, by omega⟩ := Fin.ext hkd
        rw [hkeq]
        refine (corePhysMat_last_injective_iff (by omega) hrd F).mpr ?_
        rw [mulVec_injective_iff_rank_eq_card, Fintype.card_fin]
        exact hrank_last.2
      · rw [mulVec_injective_iff_rank_eq_card, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
        exact (hrank_mid k (Nat.pos_of_ne_zero hk0) (by have := k.2; omega)).2
  exact tt_perturbation_bound (by omega) hr0 hrd F Fhat hfull hε0 hF_err hcF_ε

/-- Joint non-vacuity witness on `d = 2`, `m = ![2, 2]`, `r = fun _ ↦ 1` (`![1, 1, 1]`)
satisfying all hypotheses and conclusions of `tt_perturbation_bound` and
`tt_perturbation_bound_of_rank_eq` with `F.eval ≠ Fhat.eval`. -/
theorem exists_tt_perturbation_witness :
    ∃ (F Fhat : TensorTrain.TTDecomposition 2 ![2, 2] (fun _ ↦ 1) ℝ) (ε : ℝ),
      0 < ε ∧ 0 < ttFrobNorm F.eval ∧ F.eval ≠ Fhat.eval ∧
      (∀ k : Fin 2, Function.Injective (corePhysMat (F.cores k)).mulVec) ∧
      (∀ k : Fin 2, ‖corePhysMat (F.cores k - Fhat.cores k)‖ ≤ ε) ∧
      (2 : ℝ) * ttCoreCondConst F * ε ≤ 1 ∧
      ttFrobNorm (F.eval - Fhat.eval) / ttFrobNorm F.eval ≤
        2 * (2 : ℝ) * ttCoreCondConst F * ε := by
  let F : TensorTrain.TTDecomposition 2 ![2, 2] (fun _ ↦ 1) ℝ :=
    { cores := fun _ _ i _ ↦ if i.1 = 0 then 1 else 0 }
  let Fhat : TensorTrain.TTDecomposition 2 ![2, 2] (fun _ ↦ 1) ℝ :=
    { cores := fun k _ i _ ↦
        if k.1 = 0 then (if i.1 = 0 then 9 / 8 else 0) else (if i.1 = 0 then 1 else 0) }
  have hm_pos : ∀ k : Fin 2, 1 ≤ ![2, 2] k := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hcol_inj : ∀ k : Fin 2, Function.Injective (corePhysMat (F.cores k)).mulVec := fun k ↦ by
    intro x y hxy
    have h0 := congr_fun hxy ⟨0, hm_pos k⟩
    simp only [F, Matrix.mulVec, dotProduct, corePhysMat_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.isValue, ↓reduceIte, one_mul] at h0
    ext p
    have hp : p = (0, 0) := Subsingleton.elim p (0, 0)
    rw [hp, h0]
  have hspec_pinv : ∀ k : Fin 2, Matrix.spectralNorm (corePhysMat (F.cores k)).pinv = 1 := by
    intro k
    let i0 : Fin (![2, 2] k) := ⟨0, hm_pos k⟩
    have hpinv : (corePhysMat (F.cores k)).pinv = (corePhysMat (F.cores k))ᵀ := by
      have hgram : (corePhysMat (F.cores k))ᴴ * corePhysMat (F.cores k) = 1 := by
        ext p q
        rw [Matrix.mul_apply, Finset.sum_eq_single i0
          (fun i _ hne ↦ by
            have hni : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
            simp [F, hni])
          (fun h ↦ False.elim (h (Finset.mem_univ i0)))]
        have hpq : p = q := Subsingleton.elim p q
        rw [hpq, Matrix.one_apply_eq]
        simp [F, i0]
      rw [Matrix.pinv_eq_of_mulVec_injective (hcol_inj k), hgram, inv_one, Matrix.one_mul]
      ext p i; rfl
    have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 1 × Fin 1),
        ‖(corePhysMat (F.cores k)).toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i0
        (fun i _ hne ↦ by
          have hni : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
          change ‖((corePhysMat (F.cores k)) *ᵥ x.ofLp) i‖ ^ 2 = 0
          simp [F, Matrix.mulVec, dotProduct, hni])
        (fun h ↦ False.elim (h (Finset.mem_univ i0)))]
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
      change ‖((corePhysMat (F.cores k)) *ᵥ x.ofLp) i0‖ ^ 2 = ‖x.ofLp (0, 0)‖ ^ 2
      simp [F, i0, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hpinv, Matrix.spectralNorm_transpose]
    refine le_antisymm
      ((Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by rw [hnorm_eq x, one_mul]) ?_
    have hv := Matrix.norm_toEuclideanLin_le_spectralNorm (corePhysMat (F.cores k))
      (EuclideanSpace.single (0, 0) 1)
    have hnorm_v : ‖(EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 : ℝ))‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp
    rwa [hnorm_eq, hnorm_v, mul_one] at hv
  have hc_eq : ttCoreCondConst F = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ttCoreCondConst_def, dite_eq_left (by decide)]
      exact Finset.sup'_le _ _ fun k _ ↦ (hspec_pinv k).le
    · rw [← hspec_pinv 0]
      exact le_ttCoreCondConst F 0
  have herr : ∀ k : Fin 2, ‖corePhysMat (F.cores k - Fhat.cores k)‖ ≤ (1 / 4 : ℝ) := fun k ↦ by
    let i0 : Fin (![2, 2] k) := ⟨0, hm_pos k⟩
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_eq_single i0
      (fun i _ hne ↦ by
        have hni : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        simp [F, Fhat, hni])
      (fun h ↦ False.elim (h (Finset.mem_univ i0)))]
    rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [corePhysMat_apply, Pi.sub_apply, F, Fhat, i0, ↓reduceIte]
    split_ifs <;> norm_num
  have hne : F.eval ≠ Fhat.eval := fun heq ↦ by
    let z : (q : Fin 2) → Fin (![2, 2] q) := fun q ↦ ⟨0, hm_pos q⟩
    have hz := congr_fun heq z
    have hFe : F.eval z = 1 := by
      rw [TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.prefixMat_succ,
        TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
        Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_one,
        TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.slice_apply]
      simp [F, z]
    have hFhate : Fhat.eval z = 9 / 8 := by
      rw [TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.prefixMat_succ,
        TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
        Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_one,
        TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.slice_apply]
      simp [Fhat, z]
    rw [hFe, hFhate] at hz
    norm_num at hz
  refine ⟨F, Fhat, 1 / 4, by norm_num,
    ttFrobNorm_pos_of_injective (by decide) rfl rfl F hcol_inj, hne, hcol_inj, herr,
    by rw [hc_eq]; norm_num,
    tt_perturbation_bound (by decide) rfl rfl F Fhat hcol_inj (by norm_num) herr
      (by rw [hc_eq]; norm_num)⟩

end Papers.arxiv_2512_03333
