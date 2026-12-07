module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Chao Chen, Vishwas Rao,
   Arvind K. Saibaba, "Parametric Hierarchical Matrix Approximations to Kernel Matrices",
   arXiv:2511.03109v2, https://arxiv.org/abs/2511.03109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03109.ModifiedH2MVM
public import Papers.arxiv_2511_03109.Complexity

/-!
# Concrete Spatial-Parameter Configurations and Source-Errata Counterexamples

Concrete kernel configurations and source-errata counterexamples accompanying
`main_draft.tex` (`arXiv:2511.03109v2`,
*Parametric Hierarchical Matrix Approximations to Kernel Matrices*) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_03109.squaredExpKernel`,
  `Papers.arxiv_2511_03109.squaredExpKernel_isIsotropic`,
  `Papers.arxiv_2511_03109.squaredExpKernel_isTranslationInvariant`,
  `Papers.arxiv_2511_03109.witnessPoint3D`, `Papers.arxiv_2511_03109.witnessPoint3D_mem_cube`,
  `Papers.arxiv_2511_03109.witness_leafBound_eq_one`,
  `Papers.arxiv_2511_03109.witness_leaf_occupancy_eq_one`,
  `Papers.arxiv_2511_03109.witness_farFieldBlocks_nonempty`,
  `Papers.arxiv_2511_03109.witness_nearFieldBlocks_nonempty`,
  `Papers.arxiv_2511_03109.witnessParamH2Factors3D`,
  `Papers.arxiv_2511_03109.intended_domain_joint_witness_dim_three`,
  `Papers.arxiv_2511_03109.witnessHMatrixFactors3D`,
  `Papers.arxiv_2511_03109.witnessHMatrixFactors3D_spec`,
  `Papers.arxiv_2511_03109.witnessH2HCAFactors3D`,
  `Papers.arxiv_2511_03109.witnessH2HCAFactors3D_spec`,
  `Papers.arxiv_2511_03109.witnessPoint2D32`,
  `Papers.arxiv_2511_03109.witnessParamH2Factors2D`,
  `Papers.arxiv_2511_03109.intended_domain_witness_dim_two_rank_two`,
  `Papers.arxiv_2511_03109.intended_domain_witness_deg_two`.
* `Papers.arxiv_2511_03109.errata_lem_transfer_literal_counterexample`,
  `Papers.arxiv_2511_03109.errata_ff_h2_approx_untransposed_counterexample`,
  `Papers.arxiv_2511_03109.errata_ct_estimates_proof_step_counterexample`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`), Sections
3–6 and 8.7.2.

## Formalization Notes

Concrete counterexamples under the standing assumptions of `arXiv:2511.03109v2` paired with the
repaired statements proved in this formalization: `errata_lem_transfer_literal_counterexample`
(`main_draft.tex` line 507 and `\label{lem:transfer}`),
`errata_ff_h2_approx_untransposed_counterexample` (`\label{eqn:ff_h2_approx}` line 619 and line
845), and `errata_ct_estimates_proof_step_counterexample` (`\label{lem:ct_estimates}` line 1878).
-/

public section

namespace Papers.arxiv_2511_03109

open scoped Matrix Kronecker
open ClusterTree (Box DyadicNode gridCoord bisectClusterTree)

/-! ### 1. Squared-Exponential Kernel and Dyadic Subcube Helpers -/

/-- Squared-exponential (Gaussian) parametric kernel
$\kappa(\mathbf{x}, \mathbf{y}; \theta) = \exp(-(\|\mathbf{x} - \mathbf{y}\|_2 / \theta_0)^2)$
from `\label{tab:kern-table}` (`main_draft.tex`, line 1068). -/
noncomputable def squaredExpKernel (d : ℕ) (x y : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.exp (-(‖x - y‖ / θ 0) ^ 2)

/-- Definitional expansion of `squaredExpKernel`. -/
theorem squaredExpKernel_def (d : ℕ) (x y : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    squaredExpKernel d x y θ = Real.exp (-(‖x - y‖ / θ 0) ^ 2) := by rfl

/-- Pointwise evaluation of `squaredExpKernel`. -/
@[simp, grind =]
theorem squaredExpKernel_apply (d : ℕ) (x y : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    squaredExpKernel d x y θ = Real.exp (-(‖x - y‖ / θ 0) ^ 2) := by rfl

/-- `squaredExpKernel d` is an isotropic parametric kernel (`IsIsotropicKernel`). -/
theorem squaredExpKernel_isIsotropic (d : ℕ) : IsIsotropicKernel (squaredExpKernel d) := by
  rw [isIsotropicKernel_def]; exact ⟨fun θ r ↦ Real.exp (-(r / θ 0) ^ 2), fun _ _ _ ↦ rfl⟩

/-- `squaredExpKernel d` is translation-invariant (`IsTranslationInvariantKernel`). -/
theorem squaredExpKernel_isTranslationInvariant (d : ℕ) :
    IsTranslationInvariantKernel (squaredExpKernel d) :=
  (squaredExpKernel_isIsotropic d).isTranslationInvariant

private lemma iterBisectMem_of_strict_interior {d l : ℕ} (B : Box d) (p : Fin l → (Fin d → Fin 2))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k : Fin d, (B.iterBisect p).lo k < x k ∧ x k < (B.iterBisect p).hi k) :
    B.iterBisectMem p x := by
  induction l with
  | zero =>
    rw [Box.iterBisectMem_zero, Box.mem_toSet]; intro k
    have hk := hx k; rw [Box.iterBisect_zero] at hk; exact ⟨hk.1.le, hk.2.le⟩
  | succ l ih =>
    rw [← Fin.snoc_init_self p] at hx ⊢
    rw [Box.iterBisect_snoc] at hx; rw [Box.iterBisectMem_snoc]
    refine ⟨ih (Fin.init p) fun k ↦ ?_, ?_⟩
    · have hk := hx k; rw [Box.bisectChild_lo, Box.bisectChild_hi] at hk
      by_cases hc : p (Fin.last l) k = 0 <;> simp only [hc, ↓reduceIte] at hk
      · exact ⟨hk.1, by linarith⟩
      · exact ⟨by linarith, hk.2⟩
    · rw [Box.bisectMem_def]; intro k; have hk := hx k
      rw [Box.bisectChild_lo, Box.bisectChild_hi] at hk
      by_cases hc : p (Fin.last l) k = 0 <;> simp only [hc, ↓reduceIte] at hk ⊢ <;>
        exact ⟨hk.1.le, by first | exact hk.2 | exact hk.2.le⟩

private lemma gridCoord_two {d : ℕ} (p : Fin 2 → (Fin d → Fin 2)) (k : Fin d) :
    gridCoord p k = 2 * (p 0 k).1 + (p 1 k).1 := by
  rw [ClusterTree.gridCoord_succ, ClusterTree.gridCoord_succ, ClusterTree.gridCoord_zero]
  simp only [pow_one, pow_zero, Fin.succ_zero_eq_one]; omega

private def pathOfCoord2 {d : ℕ} (g : Fin d → ℕ) (hg : ∀ k, g k < 4) : Fin 2 → (Fin d → Fin 2) :=
  fun j k ↦ if j.1 = 0 then ⟨g k / 2, by have := hg k; omega⟩ else ⟨g k % 2, by omega⟩

private lemma gridCoord_pathOfCoord2 {d : ℕ} (g : Fin d → ℕ) (hg : ∀ k, g k < 4) (k : Fin d) :
    gridCoord (pathOfCoord2 g hg) k = g k := by
  rw [gridCoord_two]; simp only [pathOfCoord2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  omega

private def farFieldNode0 (d : ℕ) : DyadicNode d 2 := ⟨2, le_rfl, fun _ _ ↦ 0⟩
private def farFieldNode2 (d : ℕ) : DyadicNode d 2 :=
  ⟨2, le_rfl, fun j k ↦ if j.1 = 0 ∧ k.1 = 0 then 1 else 0⟩

private lemma unitCube_boxOf_lo {d lmax : ℕ} (ν : DyadicNode d lmax) (i : Fin d) :
    (ν.boxOf (Box.cube 0 1 zero_le_one d)).lo i =
      (gridCoord ν.path i : ℝ) * (1 / 2 ^ ν.level) := by
  rw [DyadicNode.boxOf_def, Box.iterBisect_cube_lo]; ring

private lemma unitCube_boxOf_hi {d lmax : ℕ} (ν : DyadicNode d lmax) (i : Fin d) :
    (ν.boxOf (Box.cube 0 1 zero_le_one d)).hi i =
      ((gridCoord ν.path i : ℝ) + 1) * (1 / 2 ^ ν.level) := by
  rw [DyadicNode.boxOf_def, Box.iterBisect_cube_hi]; ring

private lemma farFieldPair_mem_unitCube {d : ℕ} (hd : 1 ≤ d) :
    (farFieldNode0 d, farFieldNode2 d) ∈
      farFieldBlocks (lmax := 2) (Box.cube 0 1 zero_le_one d) (Real.sqrt d) := by
  let B := Box.cube 0 1 zero_le_one d
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hg0 : ∀ k : Fin d, gridCoord (farFieldNode0 d).path k = 0 := fun k ↦ by
    simp [farFieldNode0, gridCoord_two]
  have hg2 : ∀ k : Fin d, gridCoord (farFieldNode2 d).path k =
      if k.1 = 0 then 2 else 0 := fun k ↦ by
    rw [farFieldNode2, gridCoord_two]; by_cases hk : k.1 = 0 <;> simp [hk]
  rw [mem_farFieldBlocks_iff, mem_blockTreeNodes_iff, isBlockTreeNode_def]
  refine ⟨⟨rfl, fun l hl₁ hl₂ ↦ ?_⟩, ?_⟩
  · dsimp only at hl₁ hl₂; have hl : l < 2 := hl₁; interval_cases l
    · rw [DyadicNode.ancestor_zero, DyadicNode.ancestor_zero, DyadicNode.boxOf_root]
      exact Box.not_isAdmissible_self_of_diam_pos _ (by rw [Box.diam_cube]; positivity)
    · rw [Box.isAdmissible_iff, not_le]
      have hdist : (((farFieldNode0 d).ancestor 1 hl₁.le).boxOf B).dist
          (((farFieldNode2 d).ancestor 1 hl₂.le).boxOf B) = 0 := by
        rw [Box.dist_def, Finset.sum_eq_zero fun i _ ↦ ?_, Real.sqrt_zero]
        have hp₁g : gridCoord ((farFieldNode0 d).ancestor 1 hl₁.le).path i = 0 := by
          change gridCoord (fun j : Fin 1 ↦ ((farFieldNode0 d).ancestor 1 hl₁.le).path j) i = 0
          rw [ClusterTree.gridCoord_succ, ClusterTree.gridCoord_zero, DyadicNode.ancestor_path]
          simp [farFieldNode0]
        have hp₂g : gridCoord ((farFieldNode2 d).ancestor 1 hl₂.le).path i =
            if i.1 = 0 then 1 else 0 := by
          change gridCoord (fun j : Fin 1 ↦ ((farFieldNode2 d).ancestor 1 hl₂.le).path j) i = _
          rw [ClusterTree.gridCoord_succ, ClusterTree.gridCoord_zero, DyadicNode.ancestor_path]
          by_cases hi : i.1 = 0 <;> simp [farFieldNode2, hi]
        rw [unitCube_boxOf_lo, unitCube_boxOf_hi, unitCube_boxOf_lo, unitCube_boxOf_hi,
          hp₁g, hp₂g, DyadicNode.ancestor_level, DyadicNode.ancestor_level]
        by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceIte] <;> norm_num
      rw [hdist, mul_zero, DyadicNode.diam_boxOf, Box.diam_cube]
      exact lt_max_of_lt_left (by positivity)
  · rw [Box.isAdmissible_iff, DyadicNode.diam_boxOf, DyadicNode.diam_boxOf, Box.diam_cube]
    have hlev0 : (farFieldNode0 d).level = 2 := rfl
    have hlev2 : (farFieldNode2 d).level = 2 := rfl
    rw [hlev0, hlev2, max_self]
    have hdist : ((farFieldNode0 d).boxOf B).dist ((farFieldNode2 d).boxOf B) = 1 / 4 := by
      rw [Box.dist_def]
      have hsum : ∑ i : Fin d,
          ((max 0 (((farFieldNode0 d).boxOf B).lo i - ((farFieldNode2 d).boxOf B).hi i)) ^ 2 +
            (max 0 (((farFieldNode2 d).boxOf B).lo i - ((farFieldNode0 d).boxOf B).hi i)) ^ 2) =
          (1 / 4 : ℝ) ^ 2 := by
        refine (Finset.sum_eq_single ⟨0, hd⟩ ?_
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
        · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
          rw [unitCube_boxOf_lo, unitCube_boxOf_hi, unitCube_boxOf_lo, unitCube_boxOf_hi,
            hg0 i, hg2 i]; simp only [hi0, ↓reduceIte, hlev0, hlev2]; norm_num
        · rw [unitCube_boxOf_lo, unitCube_boxOf_hi, unitCube_boxOf_lo, unitCube_boxOf_hi,
            hg0 ⟨0, hd⟩, hg2 ⟨0, hd⟩]; simp only [↓reduceIte, hlev0, hlev2]; norm_num
      rw [hsum, Real.sqrt_sq (by norm_num)]
    rw [hdist]; linarith

private lemma diagLeaf_mem_nearFieldBlocks_unitCube {d lmax : ℕ} (hd : 1 ≤ d)
    (σ : DyadicNode d lmax) (hσ : σ.level = lmax) (η : ℝ) :
    (σ, σ) ∈ nearFieldBlocks (lmax := lmax) (Box.cube 0 1 zero_le_one d) η := by
  let B := Box.cube 0 1 zero_le_one d
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hdiam_pos : ∀ ν : DyadicNode d lmax, 0 < (ν.boxOf B).diam := fun ν ↦ by
    rw [DyadicNode.diam_boxOf, Box.diam_cube]; positivity
  rw [mem_nearFieldBlocks_iff, mem_blockTreeNodes_iff, isBlockTreeNode_def]
  exact ⟨⟨rfl, fun k hk₁ _ ↦
    Box.not_isAdmissible_self_of_diam_pos η (hdiam_pos (σ.ancestor k hk₁.le))⟩,
    Box.not_isAdmissible_self_of_diam_pos η (hdiam_pos σ), hσ, hσ⟩

/-! ### 2. Three-Dimensional `d = 3, lmax = 2, n = 64` Configuration -/

/-- Three-dimensional 64-point configuration on `[0, 1]^3` placing one point at the center of
each of the 64 level-2 dyadic subcubes (all coordinates lie in `{1/8, 3/8, 5/8, 7/8}`). -/
noncomputable def witnessPoint3D (i : Fin 64) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 ↦ (((i.1 / 4 ^ k.1) % 4 : ℕ) + (1 : ℝ) / 2) / 4

/-- Definitional expansion of `witnessPoint3D`. -/
theorem witnessPoint3D_def (i : Fin 64) : witnessPoint3D i =
    WithLp.toLp 2 fun k : Fin 3 ↦ (((i.1 / 4 ^ k.1) % 4 : ℕ) + (1 : ℝ) / 2) / 4 := by rfl

/-- Coordinate evaluation of `witnessPoint3D`. -/
@[simp, grind =]
theorem witnessPoint3D_apply (i : Fin 64) (k : Fin 3) :
    witnessPoint3D i k = (((i.1 / 4 ^ k.1) % 4 : ℕ) + (1 : ℝ) / 2) / 4 := by rfl

/-- Every point of `witnessPoint3D` lies inside `[0, 1]^3`. -/
theorem witnessPoint3D_mem_cube (i : Fin 64) :
    witnessPoint3D i ∈ (Box.cube 0 1 zero_le_one 3).toSet := by
  rw [Box.mem_toSet]; intro k; simp only [Box.cube_lo, Box.cube_hi, witnessPoint3D_apply]
  have hle : (((i.1 / 4 ^ k.1) % 4 : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by positivity))
  have hnn : (0 : ℝ) ≤ ((i.1 / 4 ^ k.1) % 4 : ℕ) := Nat.cast_nonneg _; constructor <;> linarith

/-- Uniformity leaf bound `leafBound 64 3 2 = 1` for `d = 3, lmax = 2, n = 64`. -/
theorem witness_leafBound_eq_one : leafBound 64 3 2 = 1 := by rw [leafBound_def]; norm_num

private lemma witnessPoint3D_iterBisectMem (i : Fin 64) :
    (Box.cube 0 1 zero_le_one 3).iterBisectMem
      (pathOfCoord2 (fun k : Fin 3 ↦ (i.1 / 4 ^ k.1) % 4) (fun _ ↦ Nat.mod_lt _ (by positivity)))
      (witnessPoint3D i) := by
  refine iterBisectMem_of_strict_interior _ _ fun k ↦ ?_
  rw [Box.iterBisect_cube_lo, Box.iterBisect_cube_hi, gridCoord_pathOfCoord2,
    witnessPoint3D_apply]
  constructor <;> linarith

/-- Every level-2 leaf cluster of `bisectClusterTree 2 witnessPoint3D [0, 1]^3` contains
exactly one point (`n_σ = 1 = leafBound 64 3 2`). -/
theorem witness_leaf_occupancy_eq_one (σ : DyadicNode 3 2) (hσ : σ.level = 2) :
    ((bisectClusterTree 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3)).indexSet σ).card = 1 := by
  rcases σ with ⟨lev, hle, path⟩; dsimp only at hσ; subst hσ
  have hg0 := ClusterTree.gridCoord_lt path 0; have hg1 := ClusterTree.gridCoord_lt path 1
  have hg2 := ClusterTree.gridCoord_lt path 2
  let i₀ : Fin 64 := ⟨gridCoord path 0 + 4 * gridCoord path 1 + 16 * gridCoord path 2, by omega⟩
  suffices hset : (bisectClusterTree 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3)).indexSet
      ⟨2, hle, path⟩ = {i₀} by rw [hset, Finset.card_singleton]
  ext i; rw [ClusterTree.bisectClusterTree_indexSet, ClusterTree.mem_bisectIndexSet,
    Finset.mem_singleton]
  constructor
  · intro hmem
    have hp := Box.iterBisectMem_unique hmem (witnessPoint3D_iterBisectMem i)
    have hc0 := congrArg (fun p ↦ gridCoord p 0) hp
    have hc1 := congrArg (fun p ↦ gridCoord p 1) hp
    have hc2 := congrArg (fun p ↦ gridCoord p 2) hp
    rw [gridCoord_pathOfCoord2] at hc0 hc1 hc2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hc0 hc1 hc2
    have hi := i.2; exact Fin.ext (by dsimp only [i₀]; omega)
  · rintro rfl
    have hp : path = pathOfCoord2 (fun k : Fin 3 ↦ (i₀.1 / 4 ^ k.1) % 4)
        (fun _ ↦ Nat.mod_lt _ (by positivity)) := by
      refine ClusterTree.gridCoord_injective 3 2 (funext fun k ↦ ?_)
      dsimp only; rw [gridCoord_pathOfCoord2]; fin_cases k
      · simp only [i₀, Fin.zero_eta]; omega
      · simp only [i₀, Fin.mk_one]; omega
      · simp only [i₀, Fin.reduceFinMk]; omega
    rw [hp]; exact witnessPoint3D_iterBisectMem i₀

/-- Non-emptiness of `farFieldBlocks` on `[0, 1]^3` at `lmax = 2` with `η = √3`. -/
theorem witness_farFieldBlocks_nonempty :
    (farFieldBlocks (lmax := 2) (Box.cube 0 1 zero_le_one 3) (Real.sqrt 3)).Nonempty :=
  ⟨(farFieldNode0 3, farFieldNode2 3), farFieldPair_mem_unitCube (by decide)⟩

/-- Non-emptiness of `nearFieldBlocks` on `[0, 1]^3` at `lmax = 2` with `η = √3`. -/
theorem witness_nearFieldBlocks_nonempty :
    (nearFieldBlocks (lmax := 2) (Box.cube 0 1 zero_le_one 3) (Real.sqrt 3)).Nonempty :=
  ⟨(farFieldNode0 3, farFieldNode0 3),
    diagLeaf_mem_nearFieldBlocks_unitCube (by decide) (farFieldNode0 3) rfl (Real.sqrt 3)⟩

/-- Exact rank-1 `ParamH2OfflineFactors` for `squaredExpKernel 3` on `witnessPoint3D` with
`d = 3, dθ = 1, lmax = 2, pₛ = 1, pθ = 1` and parameter domain `[1/4, 1]`. -/
noncomputable def witnessParamH2Factors3D :
    ParamH2OfflineFactors 1 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3) 1 1 where
  ffRanks _ _ := 1
  ffRankZero _ := rfl
  ffRankLast _ := rfl
  ffTT b := TensorTrain.TTDecomposition.ofOuterProd fun p _ ↦
    if p.1 = 0 then pttkTensor (squaredExpKernel 3) (b.1.boxOf (Box.cube 0 1 zero_le_one 3))
      (b.2.boxOf (Box.cube 0 1 zero_le_one 3)) (Box.cube (1 / 4) 1 (by norm_num) 1) 1 1
      one_pos one_pos (pttkMultiIdx (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) else 1
  nfRanks _ _ := 1
  nfRankZero _ := rfl
  nfRankLast _ := rfl
  nfTT b := TensorTrain.TTDecomposition.ofOuterProd fun q s ↦
    if h : q.1 = 0 then nfTensor (squaredExpKernel 3) witnessPoint3D
      (bisectClusterTree 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3))
      (Box.cube (1 / 4) 1 (by norm_num) 1) 1 one_pos b.1 b.2
      (nfMultiIdx (Fin.cast (by rw [(Fin.ext h : q = 0), nfTTModeDims_zero]) s) (fun _ ↦ 0))
    else 1

/-- Exact evaluation of `(witnessParamH2Factors3D.ffTT b).eval` to `pttkTensor`. -/
theorem witnessParamH2Factors3D_ffTT_eval (b : DyadicNode 3 2 × DyadicNode 3 2) :
    let B := Box.cube 0 1 zero_le_one 3
    let Bθ := Box.cube (1 / 4) 1 (by norm_num) 1
    (witnessParamH2Factors3D.ffTT b).eval =
      pttkTensor (squaredExpKernel 3) (b.1.boxOf B) (b.2.boxOf B) Bθ 1 1 one_pos one_pos := by
  intro B Bθ; ext idx; change (TensorTrain.TTDecomposition.ofOuterProd _).eval idx = _
  rw [TensorTrain.TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply]
  have hprod : (∏ p : Fin (deltaDim 3 1), if p.1 = 0 then pttkTensor (squaredExpKernel 3)
        (b.1.boxOf B) (b.2.boxOf B) Bθ 1 1 one_pos one_pos
        (pttkMultiIdx (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) else 1) =
      pttkTensor (squaredExpKernel 3) (b.1.boxOf B) (b.2.boxOf B) Bθ 1 1 one_pos one_pos
        (pttkMultiIdx (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) := by
    refine (Finset.prod_eq_single ⟨0, by rw [deltaDim_def]; omega⟩ ?_
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
    intro p _ hp; simp [show p.1 ≠ 0 from fun h0 ↦ hp (Fin.ext h0)]
  have hidx : pttkMultiIdx (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) = idx := by
    conv_rhs => rw [← pttkMultiIdx_coords idx]
    congr <;> exact Subsingleton.elim _ _
  rw [hprod, hidx]

/-- Exact evaluation of `(witnessParamH2Factors3D.nfTT b).eval` to `nfTensor`. -/
theorem witnessParamH2Factors3D_nfTT_eval (b : DyadicNode 3 2 × DyadicNode 3 2) :
    let B := Box.cube 0 1 zero_le_one 3
    let Bθ := Box.cube (1 / 4) 1 (by norm_num) 1
    let Ttree := bisectClusterTree 2 witnessPoint3D B
    (witnessParamH2Factors3D.nfTT b).eval =
      nfTensor (squaredExpKernel 3) witnessPoint3D Ttree Bθ 1 one_pos b.1 b.2 := by
  intro B Bθ Ttree; ext idx; change (TensorTrain.TTDecomposition.ofOuterProd _).eval idx = _
  rw [TensorTrain.TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply, Fin.prod_univ_two]
  simp only [Fin.val_zero, ↓reduceDIte, Fin.val_one, one_ne_zero, mul_one]
  congr 1; ext q; fin_cases q
  · simp only [Fin.zero_eta, nfMultiIdx_zero, Fin.val_cast]
  · have hlt : (idx 1).1 < 1 := (idx ((0 : Fin 1).succ)).2.trans_eq (nfTTModeDims_succ _ 1 1 0)
    change (nfMultiIdx _ _ (0 : Fin 1).succ).1 = (idx 1).1
    rw [nfMultiIdx_succ]; simp only [Fin.val_cast, Fin.val_zero]; omega

/-- **Joint three-dimensional configuration theorem** (`d = 3, lmax = 2, n = 64` on `[0, 1]^3`
with `squaredExpKernel 3` and parameter box `[1/4, 1]`): simultaneously establishes non-empty
far-field and near-field block sets, `IsParametricH2Matrix` and `IsParametricHMatrix` with exact
online matrix agreement, exact `phiInterp` and `psiInterp` block recovery on occupied leaf blocks,
exact $\mathcal{H}^2$- and $\mathcal{H}$-matrix MVM identities, and all three-dimensional
block-tree and complexity bounds. -/
theorem intended_domain_joint_witness_dim_three :
    let B := Box.cube 0 1 zero_le_one 3
    let Bθ := Box.cube (1 / 4) 1 (by norm_num) 1
    let η := Real.sqrt 3
    let Ttree := bisectClusterTree 2 witnessPoint3D B
    let F := witnessParamH2Factors3D
    (∀ i : Fin 64, witnessPoint3D i ∈ B.toSet) ∧ leafBound 64 3 2 = 1 ∧
    (∀ σ : DyadicNode 3 2, σ.level = 2 → ((Ttree.indexSet σ).card : ℝ) ≤ leafBound 64 3 2) ∧
    IsIsotropicKernel (squaredExpKernel 3) ∧ IsTranslationInvariantKernel (squaredExpKernel 3) ∧
    (farFieldBlocks (lmax := 2) B η).Nonempty ∧ (nearFieldBlocks (lmax := 2) B η).Nonempty ∧
    IsParametricH2Matrix witnessPoint3D Ttree B η 1 one_pos Bθ.toSet
      (paramH2MatrixOnline one_pos F η Bθ one_pos) ∧
    IsParametricHMatrix Ttree B η Bθ.toSet
      (paramHMatrixOnline (F.toParamHMatrixOffline one_pos) η Bθ one_pos) ∧
    (∀ θ : EuclideanSpace ℝ (Fin 1), paramH2MatrixOnline one_pos F η Bθ one_pos θ =
      paramHMatrixOnline (F.toParamHMatrixOffline one_pos) η Bθ one_pos θ) ∧
    (∃ b ∈ farFieldBlocks (lmax := 2) B η,
      0 < (Ttree.indexSet b.1).card ∧ 0 < (Ttree.indexSet b.2).card ∧
      ∀ (θ : EuclideanSpace ℝ (Fin 1))
        (i : Fin (Ttree.indexSet b.1).card) (j : Fin (Ttree.indexSet b.2).card),
        submatrixBlock (paramH2MatrixOnline one_pos F η Bθ one_pos θ)
            (clusterIndexEmb Ttree b.1) (clusterIndexEmb Ttree b.2) i j =
          phiInterp (squaredExpKernel 3) (b.1.boxOf B) (b.2.boxOf B) Bθ 1 1 one_pos one_pos
            (clusterPoints witnessPoint3D Ttree b.1 i)
            (clusterPoints witnessPoint3D Ttree b.2 j) θ) ∧
    (∃ b ∈ nearFieldBlocks (lmax := 2) B η,
      0 < (Ttree.indexSet b.1).card ∧ 0 < (Ttree.indexSet b.2).card ∧
      ∀ (θ : EuclideanSpace ℝ (Fin 1))
        (i : Fin (Ttree.indexSet b.1).card) (j : Fin (Ttree.indexSet b.2).card),
        submatrixBlock (paramH2MatrixOnline one_pos F η Bθ one_pos θ)
            (clusterIndexEmb Ttree b.1) (clusterIndexEmb Ttree b.2) i j =
          psiInterp (squaredExpKernel 3) Bθ 1 one_pos
            (clusterPoints witnessPoint3D Ttree b.1 i)
            (clusterPoints witnessPoint3D Ttree b.2 j) θ) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin 1)) (x : Fin 64 → ℝ),
      modifiedH2MVM one_pos F η Bθ one_pos θ x =
        paramH2MatrixOnline one_pos F η Bθ one_pos θ *ᵥ x ∧
      paramHMatrixMVM (F.toParamHMatrixOffline one_pos) η Bθ one_pos θ x =
        paramHMatrixOnline (F.toParamHMatrixOffline one_pos) η Bθ one_pos θ *ᵥ x) ∧
    sparsityConstant (lmax := 2) B η ≤ 3 ^ 3 * 2 ^ 3 ∧
    uniqueFarFieldCouplingCount (lmax := 2) B η ≤ 7 ^ 3 * (2 + 1) ∧
    phFarFieldOfflineFlops 2 witnessPoint3D B η 1 1 1 1 ≤
      2 * (sparsityConstant (lmax := 2) B η : ℝ) * 64 * 1 +
        (7 : ℝ) ^ 3 * (Real.logb 2 64 + 1) * deltaDim 3 1 * globalChebCount 1 1 * 1 ^ 3 +
        2 * (sparsityConstant (lmax := 2) B η : ℝ) * 64 * (Real.logb 2 64 + 1) * 1 * 1 ^ 2 ∧
    ph2FarFieldOfflineFlops 2 B η 1 1 1 1 ≤
      (7 : ℝ) ^ 3 * (Real.logb 2 64 + 1) * deltaDim 3 1 * globalChebCount 1 1 * 1 ^ 3 ∧
    ph2MvmFlops 2 witnessPoint3D B η 1 1 ≤
      64 * (4 * (sparsityConstant (lmax := 2) B η : ℝ) * 1 ^ 2 * 1 +
        3 * 1 ^ 3 + (sparsityConstant (lmax := 2) B η : ℝ) * leafBound 64 3 2) := by
  intro B Bθ η Ttree F
  have hocc : ∀ σ : DyadicNode 3 2, σ.level = 2 →
      ((Ttree.indexSet σ).card : ℝ) ≤ leafBound 64 3 2 := fun σ hσ ↦ by
    rw [witness_leaf_occupancy_eq_one σ hσ, witness_leafBound_eq_one, Nat.cast_one]
  have hleaf : 1 ≤ leafBound 64 3 2 := by rw [witness_leafBound_eq_one]
  have hfl1 := phFarFieldOfflineFlops_le (lmax := 2) (by decide) zero_le_one witnessPoint3D
    witnessPoint3D_mem_cube hleaf 1 1 1 1 (by rw [Nat.cast_one]; exact hleaf)
  have hfl2 := ph2FarFieldOfflineFlops_le (d := 3) (lmax := 2) (n := 64) (by decide)
    zero_le_one hleaf 1 1 1 1
  have hfl3 := ph2MvmFlops_dim_three_le (by decide : 1 ≤ 64) witnessPoint3D B η
    witnessPoint3D_mem_cube hocc 1 1 (by rw [Nat.cast_one]; exact hleaf)
    (by rw [Nat.cast_one]; exact hleaf)
  refine ⟨witnessPoint3D_mem_cube, witness_leafBound_eq_one, hocc, squaredExpKernel_isIsotropic 3,
    squaredExpKernel_isTranslationInvariant 3, witness_farFieldBlocks_nonempty,
    witness_nearFieldBlocks_nonempty,
    paramH2MatrixOnline_isParametricH2Matrix one_pos F η Bθ one_pos Bθ.toSet,
    paramHMatrixOnline_isParametricHMatrix (F.toParamHMatrixOffline one_pos) η Bθ one_pos
      Bθ.toSet,
    paramH2MatrixOnline_eq_paramHMatrixOnline one_pos F η Bθ one_pos, ?_, ?_, ?_,
    sparsityConstant_le_cube (by decide) 0 1 zero_le_one,
    uniqueFarFieldCouplingCount_le (by decide) 0 1 zero_le_one,
    by simpa using hfl1, by simpa using hfl2, by simpa using hfl3⟩
  · refine ⟨(farFieldNode0 3, farFieldNode2 3), farFieldPair_mem_unitCube (by decide), ?_, ?_,
      fun θ i j ↦ paramH2MatrixOnline_farField_eq_phiInterp one_pos F η Bθ one_pos
        (squaredExpKernel 3) (farFieldPair_mem_unitCube (by decide))
        (witnessParamH2Factors3D_ffTT_eval _) θ i j⟩
    · rw [witness_leaf_occupancy_eq_one (farFieldNode0 3) rfl]; exact one_pos
    · rw [witness_leaf_occupancy_eq_one (farFieldNode2 3) rfl]; exact one_pos
  · have hnf := diagLeaf_mem_nearFieldBlocks_unitCube (by decide) (farFieldNode0 3) rfl η
    refine ⟨(farFieldNode0 3, farFieldNode0 3), hnf, ?_, ?_,
      fun θ i j ↦ paramH2MatrixOnline_nearField_eq_psiInterp one_pos F η Bθ one_pos
        (squaredExpKernel 3) hnf (witnessParamH2Factors3D_nfTT_eval _) θ i j⟩ <;>
      (rw [witness_leaf_occupancy_eq_one (farFieldNode0 3) rfl]; exact one_pos)
  · intro θ x
    exact ⟨modifiedH2MVM_eq_mulVec one_pos F (fun _ ↦ zero_lt_one) η Bθ one_pos θ x,
      paramHMatrixMVM_eq_mulVec (F.toParamHMatrixOffline one_pos) η Bθ one_pos θ x⟩

/-- Concrete `HMatrixFactors` instance for `squaredExpKernel 3` on `witnessPoint3D`
(`d = 3, lmax = 2, n = 64`), instantiating far-field blocks via Phase 3 offline factors
`S_b H_b(θ)` and `T_b` of inner rank `1` and near-field blocks via `paramNearFieldBlock`. -/
noncomputable def witnessHMatrixFactors3D (θ : EuclideanSpace ℝ (Fin 1)) :
    HMatrixFactors 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3) :=
  let B := Box.cube 0 1 zero_le_one 3
  let Bθ := Box.cube (1 / 4) 1 (by norm_num) 1
  let Ttree := bisectClusterTree 2 witnessPoint3D B
  { farRank := fun _ ↦ 1
    V := fun b ↦ offlineLeftFactor witnessPoint3D Ttree (fun ν ↦ ν.boxOf B) one_pos b.1
        (witnessParamH2Factors3D.ffTT b) *
      pttkOnlineParamMat (witnessParamH2Factors3D.ffTT b) Bθ one_pos θ
    Y := fun b ↦ offlineRightFactor witnessPoint3D Ttree (fun ν ↦ ν.boxOf B) one_pos b.2
      (witnessParamH2Factors3D.ffTT b)
    D := fun b ↦ paramNearFieldBlock witnessParamH2Factors3D Bθ one_pos θ b }

/-- Far-field inner rank of `witnessHMatrixFactors3D` equals `1`. -/
@[simp, grind =]
theorem witnessHMatrixFactors3D_farRank (θ : EuclideanSpace ℝ (Fin 1))
    (b : DyadicNode 3 2 × DyadicNode 3 2) :
    (witnessHMatrixFactors3D θ).farRank b = 1 := by rfl

/-- Near-field block of `witnessHMatrixFactors3D` equals `paramNearFieldBlock`. -/
@[simp, grind =]
theorem witnessHMatrixFactors3D_D (θ : EuclideanSpace ℝ (Fin 1))
    (b : DyadicNode 3 2 × DyadicNode 3 2) :
    (witnessHMatrixFactors3D θ).D b =
      paramNearFieldBlock witnessParamH2Factors3D
        (Box.cube (1 / 4) 1 (by norm_num) 1) one_pos θ b := by rfl

/-- Specification of `witnessHMatrixFactors3D` (`alg:matrix_vector_mult_H`): verifies
`IsHMatrixOfRank` of rank `1`, exact agreement of `blockAssemble` with `paramHMatrixOnline` on
`squaredExpKernel 3`, and `hMatrixMVM` correctness (`hMatrixMVM_eq_mulVec`) and agreement with
`paramHMatrixMVM`. -/
theorem witnessHMatrixFactors3D_spec (θ : EuclideanSpace ℝ (Fin 1)) :
    let B := Box.cube 0 1 zero_le_one 3
    let Bθ := Box.cube (1 / 4) 1 (by norm_num) 1
    let η := Real.sqrt 3
    let H := witnessHMatrixFactors3D θ
    let H₀ := witnessParamH2Factors3D.toParamHMatrixOffline one_pos
    IsHMatrixOfRank 2 witnessPoint3D B η 1 (blockAssemble 2 witnessPoint3D B η (H.block η)) ∧
    blockAssemble 2 witnessPoint3D B η (H.block η) =
      paramHMatrixOnline H₀ η Bθ one_pos θ ∧
    (∀ x : Fin 64 → ℝ,
      hMatrixMVM 2 witnessPoint3D B η H x =
        blockAssemble 2 witnessPoint3D B η (H.block η) *ᵥ x ∧
      hMatrixMVM 2 witnessPoint3D B η H x = paramHMatrixMVM H₀ η Bθ one_pos θ x) := by
  intro B Bθ η H H₀
  have hmat : blockAssemble 2 witnessPoint3D B η (H.block η) =
      paramHMatrixOnline H₀ η Bθ one_pos θ := by
    dsimp only [H, H₀]
    rw [paramHMatrixOnline_def, ParamH2OfflineFactors.toParamHMatrixOffline_def]
    congr 1; funext b
    rw [HMatrixFactors.block_def, paramHMatrixOnlineBlock_def]; rfl
  exact ⟨blockAssemble_hMatrix_isHMatrixOfRank 2 witnessPoint3D B η 1 H (fun _ _ ↦ le_rfl),
    hmat, fun x ↦ ⟨hMatrixMVM_eq_mulVec 2 witnessPoint3D B η H x, by
      rw [hMatrixMVM_eq_mulVec, hmat, ← paramHMatrixMVM_eq_mulVec]⟩⟩

/-- Concrete `H2HCAFactors` instance for `squaredExpKernel 3` on `witnessPoint3D`
(`d = 3, lmax = 2, n = 64, pₛ = 1`), representing `couplingMat (squaredExpKernel 3)` on the
`1 × 1` Chebyshev grid with `acaRank b = 1` and exact kernel near-field blocks. -/
noncomputable def witnessH2HCAFactors3D (θ : EuclideanSpace ℝ (Fin 1)) :
    H2HCAFactors 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3) 1 where
  acaRank _ := 1
  Xfac b := Matrix.of fun c _ ↦
    couplingMat (squaredExpKernel 3) (b.1.boxOf (Box.cube 0 1 zero_le_one 3))
      (b.2.boxOf (Box.cube 0 1 zero_le_one 3)) 1 one_pos θ c 0
  Yfac _ := Matrix.of fun _ _ ↦ 1
  D b := submatrixBlock (kernelMatrix witnessPoint3D (squaredExpKernel 3) θ)
    (clusterIndexEmb (bisectClusterTree 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3)) b.1)
    (clusterIndexEmb (bisectClusterTree 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3)) b.2)

/-- Definitional expansion of `witnessH2HCAFactors3D`. -/
theorem witnessH2HCAFactors3D_def (θ : EuclideanSpace ℝ (Fin 1)) :
    witnessH2HCAFactors3D θ =
      { acaRank := fun _ ↦ 1
        Xfac := fun b ↦ Matrix.of fun c _ ↦
          couplingMat (squaredExpKernel 3) (b.1.boxOf (Box.cube 0 1 zero_le_one 3))
            (b.2.boxOf (Box.cube 0 1 zero_le_one 3)) 1 one_pos θ c 0
        Yfac := fun _ ↦ Matrix.of fun _ _ ↦ 1
        D := fun b ↦ submatrixBlock (kernelMatrix witnessPoint3D (squaredExpKernel 3) θ)
          (clusterIndexEmb
            (bisectClusterTree 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3)) b.1)
          (clusterIndexEmb
            (bisectClusterTree 2 witnessPoint3D (Box.cube 0 1 zero_le_one 3)) b.2) } := by rfl

/-- Specification of `witnessH2HCAFactors3D`: verifies
`H2HCAFactors.toMatrix_isHMatrixOfRank`, `H2HCAFactors.mvm_eq_mulVec`, and exact agreement with
`h2MatrixMVM` on `squaredExpKernel 3`. -/
theorem witnessH2HCAFactors3D_spec (θ : EuclideanSpace ℝ (Fin 1)) :
    let B := Box.cube 0 1 zero_le_one 3
    let η := Real.sqrt 3
    let Fhca := witnessH2HCAFactors3D θ
    IsHMatrixOfRank 2 witnessPoint3D B η (min (1 ^ 3) 1) (Fhca.toMatrix η one_pos) ∧
    Fhca.couplingMat =
      (fun b ↦ couplingMat (squaredExpKernel 3) (b.1.boxOf B) (b.2.boxOf B) 1 one_pos θ) ∧
    (∀ x : Fin 64 → ℝ,
      h2MatrixMVMWith witnessPoint3D B η 1 one_pos Fhca.couplingMat Fhca.D x =
        Fhca.toMatrix η one_pos *ᵥ x ∧
      h2MatrixMVMWith witnessPoint3D B η 1 one_pos Fhca.couplingMat Fhca.D x =
        h2MatrixMVM 2 witnessPoint3D B η (squaredExpKernel 3) 1 one_pos θ x) := by
  intro B η Fhca
  have hcoup : Fhca.couplingMat =
      fun b ↦ couplingMat (squaredExpKernel 3) (b.1.boxOf B) (b.2.boxOf B) 1 one_pos θ := by
    funext b; ext c₁ c₂
    dsimp only [Fhca, witnessH2HCAFactors3D]
    rw [H2HCAFactors.couplingMat_def, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.of_apply, Matrix.transpose_apply, mul_one]
    congr 1; exact Fin.ext (by have := c₂.2; omega)
  refine ⟨Fhca.toMatrix_isHMatrixOfRank η one_pos 1 (fun _ _ ↦ le_rfl), hcoup, fun x ↦
    ⟨Fhca.mvm_eq_mulVec (fun _ ↦ zero_lt_one) η one_pos x, ?_⟩⟩
  rw [h2MatrixMVM_def, hcoup]; rfl

/-! ### 3. Non-Scalar Two-Dimensional Rank-2 Configuration (`d = 2, lmax = 2, n = 32, pₛ = 2`) -/

/-- Two-dimensional 32-point configuration on `[0, 1]^2` placing two distinct interior points
inside each of the `4^2 = 16` level-2 dyadic subsquares (`leafBound 32 2 2 = 2`). -/
noncomputable def witnessPoint2D32 (i : Fin 32) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k : Fin 2 ↦
    (((i.1 / (2 * 4 ^ k.1)) % 4 : ℕ) + ((i.1 % 2 : ℕ) + (1 : ℝ)) / 3) / 4

/-- Definitional expansion of `witnessPoint2D32`. -/
theorem witnessPoint2D32_def (i : Fin 32) :
    witnessPoint2D32 i = WithLp.toLp 2 fun k : Fin 2 ↦
      (((i.1 / (2 * 4 ^ k.1)) % 4 : ℕ) + ((i.1 % 2 : ℕ) + (1 : ℝ)) / 3) / 4 := by rfl

/-- Coordinate evaluation of `witnessPoint2D32`. -/
@[simp, grind =]
theorem witnessPoint2D32_apply (i : Fin 32) (k : Fin 2) :
    witnessPoint2D32 i k =
      (((i.1 / (2 * 4 ^ k.1)) % 4 : ℕ) + ((i.1 % 2 : ℕ) + (1 : ℝ)) / 3) / 4 := by rfl

private lemma witnessPoint2D32_mem_cube (i : Fin 32) :
    witnessPoint2D32 i ∈ (Box.cube 0 1 zero_le_one 2).toSet := by
  rw [Box.mem_toSet]; intro k; simp only [Box.cube_lo, Box.cube_hi, witnessPoint2D32_apply]
  have hg : (((i.1 / (2 * 4 ^ k.1)) % 4 : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by positivity))
  have hr : ((i.1 % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by positivity))
  have hg0 : (0 : ℝ) ≤ ((i.1 / (2 * 4 ^ k.1)) % 4 : ℕ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (i.1 % 2 : ℕ) := Nat.cast_nonneg _
  constructor <;> linarith

private lemma witnessPoint2D32_iterBisectMem (i : Fin 32) :
    (Box.cube 0 1 zero_le_one 2).iterBisectMem
      (pathOfCoord2 (fun k : Fin 2 ↦ (i.1 / (2 * 4 ^ k.1)) % 4)
        (fun _ ↦ Nat.mod_lt _ (by positivity)))
      (witnessPoint2D32 i) := by
  refine iterBisectMem_of_strict_interior _ _ fun k ↦ ?_
  rw [Box.iterBisect_cube_lo, Box.iterBisect_cube_hi, gridCoord_pathOfCoord2,
    witnessPoint2D32_apply]
  have hr0 : (0 : ℝ) ≤ (i.1 % 2 : ℕ) := Nat.cast_nonneg _
  have hr1 : ((i.1 % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by positivity))
  constructor <;> linarith

private lemma witnessPoint2D32_leaf_card (σ : DyadicNode 2 2) (hσ : σ.level = 2) :
    ((bisectClusterTree 2 witnessPoint2D32 (Box.cube 0 1 zero_le_one 2)).indexSet σ).card = 2 := by
  rcases σ with ⟨lev, hle, path⟩; dsimp only at hσ; subst hσ
  have hg0 := ClusterTree.gridCoord_lt path 0; have hg1 := ClusterTree.gridCoord_lt path 1
  let i₀ : Fin 32 := ⟨2 * gridCoord path 0 + 8 * gridCoord path 1, by omega⟩
  let i₁ : Fin 32 := ⟨2 * gridCoord path 0 + 8 * gridCoord path 1 + 1, by omega⟩
  suffices hset : (bisectClusterTree 2 witnessPoint2D32 (Box.cube 0 1 zero_le_one 2)).indexSet
      ⟨2, hle, path⟩ = {i₀, i₁} by
    rw [hset, Finset.card_pair]; intro heq; have hv := congrArg Fin.val heq; dsimp [i₀, i₁] at hv
    omega
  ext i
  rw [ClusterTree.bisectClusterTree_indexSet, ClusterTree.mem_bisectIndexSet,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hmem
    have hp := Box.iterBisectMem_unique hmem (witnessPoint2D32_iterBisectMem i)
    have hc0 := congrArg (fun p ↦ gridCoord p 0) hp
    have hc1 := congrArg (fun p ↦ gridCoord p 1) hp
    rw [gridCoord_pathOfCoord2] at hc0 hc1
    simp only [Fin.val_zero, Fin.val_one] at hc0 hc1
    have hi := i.2
    have hcases : i.1 = 2 * gridCoord path 0 + 8 * gridCoord path 1 ∨
        i.1 = 2 * gridCoord path 0 + 8 * gridCoord path 1 + 1 := by omega
    exact hcases.elim (fun h0 ↦ Or.inl (Fin.ext h0)) (fun h1 ↦ Or.inr (Fin.ext h1))
  · intro hpair
    have hp : path = pathOfCoord2 (fun k : Fin 2 ↦ (i.1 / (2 * 4 ^ k.1)) % 4)
        (fun _ ↦ Nat.mod_lt _ (by positivity)) := by
      refine ClusterTree.gridCoord_injective 2 2 (funext fun k ↦ ?_)
      dsimp only; rw [gridCoord_pathOfCoord2]
      rcases hpair with rfl | rfl <;> fin_cases k <;>
        (simp only [i₀, i₁, Fin.zero_eta, Fin.mk_one]; omega)
    rw [hp]; exact witnessPoint2D32_iterBisectMem i

/-- Non-scalar `ParamH2OfflineFactors` on `witnessPoint2D32` (`d = 2, dθ = 1, lmax = 2, n = 32,
pₛ = 2, pθ = 2`, cluster-basis dimension `2 ^ 2 = 4`) with interior far-field TT ranks
`(1, 2, 2, 2, 2, 1)`, near-field TT ranks `(1, 2, 1)`, and non-diagonal TT cores. -/
noncomputable def witnessParamH2Factors2D :
    ParamH2OfflineFactors 1 2 witnessPoint2D32 (Box.cube 0 1 zero_le_one 2) 2 2 where
  ffRanks _ r := match r.1 with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | _ => 1
  ffRankZero _ := rfl
  ffRankLast _ := by rw [Fin.val_last, deltaDim_def]; rfl
  ffTT _ :=
    { cores := fun p α s β ↦
        match p.1 with
        | 0 => if s.1 = β.1 ∨ (s.1 = 0 ∧ β.1 = 1) then 1 else 0
        | 1 => if (s.1 = 0 ∧ α.1 = β.1) ∨ (s.1 = 1 ∧ α.1 = 0 ∧ β.1 = 1) then 1 else 0
        | 2 => if α.1 = β.1 ∨ (α.1 = 0 ∧ β.1 = 1 ∧ s.1 = 0) then 1 else 0
        | 3 => if (s.1 = 0 ∧ α.1 = β.1) ∨ (s.1 = 1 ∧ α.1 = 0 ∧ β.1 = 1) then 1 else 0
        | _ => if α.1 = s.1 ∨ (α.1 = 0 ∧ s.1 = 1) then 1 else 0 }
  nfRanks _ := ![1, 2, 1]
  nfRankZero _ := rfl
  nfRankLast _ := rfl
  nfTT _ :=
    { cores := fun q α s β ↦
        if q.1 = 0 then (if s.1 % 2 = β.1 then 1 else 0)
        else ((α.1 + 1 : ℝ) * (s.1 + 1 : ℝ)) }

/-- Far-field TT rank profile of `witnessParamH2Factors2D`. -/
@[simp, grind =]
theorem witnessParamH2Factors2D_ffRanks (b : DyadicNode 2 2 × DyadicNode 2 2)
    (r : Fin (deltaDim 2 1 + 1)) :
    witnessParamH2Factors2D.ffRanks b r =
      match r.1 with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | _ => 1 := by rfl

/-- Near-field TT rank profile of `witnessParamH2Factors2D`. -/
@[simp, grind =]
theorem witnessParamH2Factors2D_nfRanks (b : DyadicNode 2 2 × DyadicNode 2 2)
    (r : Fin 3) :
    witnessParamH2Factors2D.nfRanks b r = (![1, 2, 1] : Fin 3 → ℕ) r := by rfl

private lemma prefixMat_eq_of_eq_len {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℝ) {k : ℕ} (hk : k ≤ d) (heq : d = k)
    (idx : (p : Fin d) → Fin (n p)) (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩))
    (β : Fin (r ⟨d, Nat.lt_succ_self d⟩)) :
    T.prefixMat d le_rfl idx α β = T.prefixMat k hk idx α (Fin.cast (by subst heq; rfl) β) := by
  subst heq; rfl

/-- **Non-scalar two-dimensional rank-2 configuration theorem** (`d = 2, dθ = 1, lmax = 2,
n = 32, pₛ = 2, pθ = 2` on `[0, 1]^2` with cluster-basis dimension `2 ^ 2 = 4` and interior TT
ranks `2`): simultaneously verifies non-empty far-field and near-field block sets, uniform leaf
occupancy `2 ≤ leafBound 32 2 2 = 2`, interior TT ranks equal to `2` with non-diagonal `4 × 4`
`paramH2OnlineCoupling`, `modifiedH2MVM_eq_mulVec` and `modifiedH2MVM_eq_paramHMatrixMVM` on
`Fin 32 → ℝ`, the explicit $d = 2$ expansion `ttmvCoupleMulVec_fin_two` on `Fin (2 ^ 2) → ℝ`,
and `IsHMatrixOfRank` bounds (`rank ≤ 4` for `paramH2MatrixOnline` and `rank ≤ 2` for
`paramHMatrixOnline`). -/
theorem intended_domain_witness_dim_two_rank_two :
    let B2 := Box.cube 0 1 zero_le_one 2
    let Bθ := Box.cube (1 / 4) 1 (by norm_num) 1
    let η := Real.sqrt 2
    let Ttree2 := bisectClusterTree 2 witnessPoint2D32 B2
    let F2 := witnessParamH2Factors2D
    (∀ i : Fin 32, witnessPoint2D32 i ∈ B2.toSet) ∧
    (farFieldBlocks (lmax := 2) B2 η).Nonempty ∧
    (nearFieldBlocks (lmax := 2) B2 η).Nonempty ∧
    leafBound 32 2 2 = 2 ∧
    (∀ σ : DyadicNode 2 2, σ.level = 2 → ((Ttree2.indexSet σ).card : ℝ) ≤ 2) ∧
    (∀ b, F2.ffRanks b ⟨1, by rw [deltaDim_def]; decide⟩ = 2 ∧
      F2.ffRanks b ⟨2, by rw [deltaDim_def]; decide⟩ = 2 ∧
      F2.ffRanks b ⟨3, by rw [deltaDim_def]; decide⟩ = 2 ∧
      F2.ffRanks b ⟨4, by rw [deltaDim_def]; decide⟩ = 2 ∧
      F2.nfRanks b 1 = 2) ∧
    (∃ (b : DyadicNode 2 2 × DyadicNode 2 2) (θ₀ : EuclideanSpace ℝ (Fin 1)),
      b ∈ farFieldBlocks (lmax := 2) B2 η ∧
      paramH2OnlineCoupling F2 Bθ two_pos θ₀ b 0 2 = 3) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin 1)) (x : Fin 32 → ℝ),
      modifiedH2MVM two_pos F2 η Bθ two_pos θ x =
        paramH2MatrixOnline two_pos F2 η Bθ two_pos θ *ᵥ x ∧
      modifiedH2MVM two_pos F2 η Bθ two_pos θ x =
        paramHMatrixMVM (F2.toParamHMatrixOffline two_pos) η Bθ two_pos θ x) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin 1)) (b : DyadicNode 2 2 × DyadicNode 2 2)
        (xhat : Fin (2 ^ 2) → ℝ),
      let xhat₁ := Matrix.flattenMat
        (Matrix.reshapeVec (m := 2) (n := 2) (xhat ∘ Fin.cast (sq 2).symm) *
          (pttkLastRightCoreMat (F2.ffTT b) (by decide) (F2.ffRankLast b))ᵀ)
      let xhat₂ := pttkLeftCoreUnfold2 (F2.ffTT b) 1 (by decide) *ᵥ
        (pttkOnlineParamMat (F2.ffTT b) Bθ two_pos θ *ᵥ
          (pttkRightCoreUnfold1 (F2.ffTT b) 0 (by decide) *ᵥ xhat₁))
      ttmvCoupleMulVec F2 Bθ two_pos θ b xhat =
        Matrix.flattenMat
          (pttkFirstLeftCoreMat (F2.ffTT b) (by decide) (F2.ffRankZero b) *
            Matrix.reshapeVec xhat₂) ∘ Fin.cast (sq 2)) ∧
    (∀ θ : EuclideanSpace ℝ (Fin 1),
      IsHMatrixOfRank 2 witnessPoint2D32 B2 η (2 ^ 2)
        (paramH2MatrixOnline two_pos F2 η Bθ two_pos θ) ∧
      IsHMatrixOfRank 2 witnessPoint2D32 B2 η 2
        (paramHMatrixOnline (F2.toParamHMatrixOffline two_pos) η Bθ two_pos θ)) := by
  intro B2 Bθ η Ttree2 F2
  have hlb : leafBound 32 2 2 = 2 := by rw [leafBound_def]; norm_num
  have hocc : ∀ σ : DyadicNode 2 2, σ.level = 2 → ((Ttree2.indexSet σ).card : ℝ) ≤ 2 :=
    fun σ hσ ↦ by rw [witnessPoint2D32_leaf_card σ hσ]; norm_num
  have hB2 : ∀ k : Fin 2, B2.lo k < B2.hi k := fun _ ↦ zero_lt_one
  refine ⟨witnessPoint2D32_mem_cube,
    ⟨(farFieldNode0 2, farFieldNode2 2), farFieldPair_mem_unitCube (by decide)⟩,
    ⟨(farFieldNode0 2, farFieldNode0 2),
      diagLeaf_mem_nearFieldBlocks_unitCube (by decide) (farFieldNode0 2) rfl η⟩,
    hlb, hocc, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_,
    fun θ x ↦ ⟨modifiedH2MVM_eq_mulVec two_pos F2 hB2 η Bθ two_pos θ x,
      modifiedH2MVM_eq_paramHMatrixMVM two_pos F2 hB2 η Bθ two_pos θ x⟩,
    fun θ b xhat ↦ ttmvCoupleMulVec_fin_two F2 Bθ two_pos θ b xhat,
    fun θ ↦ ⟨paramH2MatrixOnline_isHMatrixOfRank two_pos F2 η Bθ two_pos θ,
      paramHMatrixOnline_isHMatrixOfRank (F2.toParamHMatrixOffline two_pos) η Bθ two_pos 2
        (fun _ _ ↦ by rw [ParamH2OfflineFactors.toParamHMatrixOffline_def]; exact le_rfl) θ⟩⟩
  let b₀ : DyadicNode 2 2 × DyadicNode 2 2 := (farFieldNode0 2, farFieldNode2 2)
  let k₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  let θ₀ : EuclideanSpace ℝ (Fin 1) := boxChebNode Bθ 2 two_pos k₀
  refine ⟨b₀, θ₀, farFieldPair_mem_unitCube (by decide), ?_⟩
  let i₀ : Fin 2 → Fin 2 := ![0, 0]
  let j₂ : Fin 2 → Fin 2 := ![0, 1]
  have hi₀ : colMajorEquivConst 2 2 i₀ = 0 := by
    ext; rw [val_colMajorEquivConst, Matrix.val_colMajorEquiv, Fin.sum_univ_two]; decide
  have hj₂ : colMajorEquivConst 2 2 j₂ = 2 := by
    ext; rw [val_colMajorEquivConst, Matrix.val_colMajorEquiv, Fin.sum_univ_two]; decide
  have hBθ : ∀ k : Fin 1, Bθ.lo k < Bθ.hi k := fun _ ↦ by dsimp [Bθ]; norm_num
  rw [← hi₀, ← hj₂, paramH2OnlineCoupling_def, pttk_factorization_eq, pttkContractedTensor_def]
  simp only [θ₀, boxLagrangePoly_at_node hBθ 2 two_pos, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h5 : 5 ≤ deltaDim 2 1 := by rw [deltaDim_def]
  rw [TensorTrain.TTDecomposition.eval_def,
    prefixMat_eq_of_eq_len (F2.ffTT b₀) h5 (deltaDim_def 2 1)]
  rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
    Matrix.one_mul]
  simp only [Matrix.mul_apply, TensorTrain.TTDecomposition.slice_apply, i₀, j₂, k₀]
  dsimp [F2, witnessParamH2Factors2D]
  simp only [Fin.isValue, val_pttkMultiIdx, Order.lt_two_iff, zero_le, ↓reduceDIte, Fin.zero_eta,
    Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, true_and, Std.le_refl, Fin.mk_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_ne_one, Fin.val_eq_zero_iff, false_and,
    or_false, mul_ite, mul_one, mul_zero, lt_self_iff_false, Nat.reduceAdd, Nat.lt_add_one,
    and_true, Nat.not_ofNat_le_one, tsub_self, Nat.reduceLT, Nat.reduceSub, Nat.mod_succ]
  repeat' (erw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]; norm_num1)
  norm_num

/-! ### 4. Multi-Node Chebyshev-Lagrange Configuration (`d = 1, lmax = 2, n = 8, pₛ = 2`) -/

private noncomputable def witnessPoint1D8 (i : Fin 8) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ ((i.1 : ℝ) + 1 / 2) / 8

private lemma witnessPoint1D8_mem_cube (i : Fin 8) :
    witnessPoint1D8 i ∈ (Box.cube 0 1 zero_le_one 1).toSet := by
  rw [Box.mem_toSet]; intro k; simp only [Box.cube_lo, Box.cube_hi, witnessPoint1D8]
  have hi : (i.1 : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ i.2
  have h0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _; constructor <;> linarith

private lemma witnessPoint1D8_iterBisectMem (i : Fin 8) :
    (Box.cube 0 1 zero_le_one 1).iterBisectMem
      (pathOfCoord2 (fun _ : Fin 1 ↦ i.1 / 2) (fun _ ↦ by omega)) (witnessPoint1D8 i) := by
  refine iterBisectMem_of_strict_interior _ _ fun k ↦ ?_
  rw [Box.iterBisect_cube_lo, Box.iterBisect_cube_hi, gridCoord_pathOfCoord2]
  simp only [witnessPoint1D8]
  have hlo : 2 * ((i.1 / 2 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.mul_div_le i.1 2
  have hhi : (i.1 : ℝ) ≤ 2 * ((i.1 / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : i.1 ≤ 2 * (i.1 / 2) + 1)
  norm_num; constructor <;> linarith

private lemma witnessPoint1D8_indexSet_eq (σ : DyadicNode 1 2) (hσ : σ.level = 2) :
    (bisectClusterTree 2 witnessPoint1D8 (Box.cube 0 1 zero_le_one 1)).indexSet σ =
      {⟨2 * gridCoord σ.path 0,
          by have h := (ClusterTree.gridCoord_lt σ.path 0).trans_eq (by rw [hσ]); omega⟩,
       ⟨2 * gridCoord σ.path 0 + 1,
          by have h := (ClusterTree.gridCoord_lt σ.path 0).trans_eq (by rw [hσ]); omega⟩} := by
  rcases σ with ⟨lev, hle, path⟩; dsimp only at hσ ⊢; subst hσ; ext i
  rw [ClusterTree.bisectClusterTree_indexSet, ClusterTree.mem_bisectIndexSet,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hmem
    have hc := congrArg (fun p ↦ gridCoord p 0)
      (Box.iterBisectMem_unique hmem (witnessPoint1D8_iterBisectMem i))
    rw [gridCoord_pathOfCoord2] at hc; dsimp only at hc
    have hi : i.1 = 2 * gridCoord path 0 ∨ i.1 = 2 * gridCoord path 0 + 1 := by omega
    exact hi.elim (fun h0 ↦ Or.inl (Fin.ext h0)) (fun h1 ↦ Or.inr (Fin.ext h1))
  · intro hpair
    have hdiv : i.1 / 2 = gridCoord path 0 := by
      rcases hpair with rfl | rfl <;> (dsimp only; omega)
    have hp : path = pathOfCoord2 (fun _ : Fin 1 ↦ i.1 / 2) (fun _ ↦ by omega) := by
      refine ClusterTree.gridCoord_injective 1 2 (funext fun k ↦ ?_)
      dsimp only; fin_cases k; rw [gridCoord_pathOfCoord2, Fin.zero_eta, hdiv]
    rw [hp]; exact witnessPoint1D8_iterBisectMem i

/-- Multi-node Chebyshev-Lagrange configuration (`d = 1, lmax = 2, n = 8, pₛ = 2` on `[0, 1]`):
verifies `leafBound 8 1 2 = 2`, exact two-point occupancy on every leaf cluster, non-empty
far-field and near-field block sets, degree-1 nested transfer `lem_transfer_bisectClusterTree`,
and fast $\mathcal{H}^2$-matrix–vector multiplication `h2MatrixMVM_eq_mulVec`. -/
theorem intended_domain_witness_deg_two :
    let B := Box.cube 0 1 zero_le_one 1
    let η := Real.sqrt 1
    ∃ X : Fin 8 → EuclideanSpace ℝ (Fin 1),
      (∀ i : Fin 8, X i ∈ B.toSet) ∧ leafBound 8 1 2 = 2 ∧ (2 : ℝ) ≤ leafBound 8 1 2 ∧
      (∀ σ : DyadicNode 1 2, σ.level = 2 → ((bisectClusterTree 2 X B).indexSet σ).card = 2) ∧
      (farFieldBlocks (lmax := 2) B η).Nonempty ∧ (nearFieldBlocks (lmax := 2) B η).Nonempty ∧
      (∀ (σ σ' : DyadicNode 1 2), σ' ∈ (bisectClusterTree 2 X B).children σ →
        rowSelectMat (bisectClusterTree 2 X B) σ σ' *
            clusterBasis X (bisectClusterTree 2 X B) (fun ν ↦ ν.boxOf B) 2 two_pos σ =
          clusterBasis X (bisectClusterTree 2 X B) (fun ν ↦ ν.boxOf B) 2 two_pos σ' *
            transferMat (fun ν ↦ ν.boxOf B) 2 two_pos σ σ') ∧
      (∀ (θ : EuclideanSpace ℝ (Fin 1)) (x : Fin 8 → ℝ),
        h2MatrixMVM 2 X B η (squaredExpKernel 1) 2 two_pos θ x =
          blockAssemble 2 X B η (h2Block X B η 2 two_pos
            (fun b ↦ couplingMat (squaredExpKernel 1) (b.1.boxOf B) (b.2.boxOf B) 2 two_pos θ)
            (fun b ↦ submatrixBlock (kernelMatrix X (squaredExpKernel 1) θ)
              (clusterIndexEmb (bisectClusterTree 2 X B) b.1)
              (clusterIndexEmb (bisectClusterTree 2 X B) b.2))) *ᵥ x) := by
  intro B η
  have hlb : leafBound 8 1 2 = 2 := by rw [leafBound_def]; norm_num
  have hB : ∀ k : Fin 1, B.lo k < B.hi k := fun _ ↦ zero_lt_one
  refine ⟨witnessPoint1D8, witnessPoint1D8_mem_cube, hlb, by linarith, fun σ hσ ↦ ?_,
    ⟨(farFieldNode0 1, farFieldNode2 1), by simpa [B, η] using farFieldPair_mem_unitCube le_rfl⟩,
    ⟨(farFieldNode0 1, farFieldNode0 1),
      diagLeaf_mem_nearFieldBlocks_unitCube le_rfl (farFieldNode0 1) rfl η⟩,
    fun σ σ' hmem ↦ lem_transfer_bisectClusterTree witnessPoint1D8 hB 2 two_pos hmem,
    fun θ x ↦ h2MatrixMVM_eq_mulVec witnessPoint1D8 hB η (squaredExpKernel 1) 2 two_pos θ x⟩
  rw [witnessPoint1D8_indexSet_eq σ hσ, Finset.card_pair]
  intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega

/-! ### 4. Counterexamples and Repaired Identities for Source Discrepancies -/

private lemma colMajorEquivConst_one (c : Fin (2 ^ 1)) :
    colMajorEquivConst 1 2 (fun _ ↦ c) = c := by
  ext; rw [val_colMajorEquivConst, Matrix.val_colMajorEquiv, Fin.sum_univ_one]; simp

private lemma colMajorEquivConst_one_symm (c : Fin (2 ^ 1)) :
    (colMajorEquivConst 1 2).symm c = fun _ ↦ c :=
  (colMajorEquivConst 1 2).symm_apply_eq.mpr (colMajorEquivConst_one c).symm

private lemma sum_fin1_fin2 (f : (Fin 1 → Fin 2) → ℝ) :
    (∑ idx : Fin 1 → Fin 2, f idx) = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  have heq : (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases g0 : g 0 with ⟨v, hv⟩; interval_cases v
    · exact Or.inl (funext fun k ↦ by fin_cases k; exact g0)
    · exact Or.inr (funext fun k ↦ by fin_cases k; exact g0)
  rw [heq, Finset.sum_pair (fun h ↦ absurd (congrFun h 0) (by decide))]

private lemma affine_poly_eval_midpoint {q : Polynomial ℝ} (hq : q.natDegree ≤ 1) (u v : ℝ) :
    2 * q.eval ((u + v) / 2) = q.eval u + q.eval v := by
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring

private lemma affine_poly_const_of_eval_eq {q : Polynomial ℝ} (hq : q.natDegree ≤ 1) {u v : ℝ}
    (huv : u ≠ v) (heq : q.eval u = q.eval v) (x : ℝ) : q.eval x = q.eval u := by
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq] at heq ⊢
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    at heq ⊢
  have hc1 : q.coeff 1 = 0 :=
    (mul_eq_zero.mp (by linarith : q.coeff 1 * (u - v) = 0)).resolve_right (sub_ne_zero.mpr huv)
  simp [hc1]

private lemma chebNode1D_two_sum (a b : ℝ) :
    chebNode1D a b 2 two_pos 0 + chebNode1D a b 2 two_pos 1 = a + b := by
  have hsum := Polynomial.Chebyshev.sum_eval_T_chebyshevZeroNode 1 (k := 1) (by omega)
  rw [Fin.sum_univ_two] at hsum
  simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, one_ne_zero,
    ↓reduceIte] at hsum
  have hsum' : Polynomial.Chebyshev.chebyshevZeroNode (2 - 1) 0 +
      Polynomial.Chebyshev.chebyshevZeroNode (2 - 1) 1 = 0 := hsum
  rw [chebNode1D_def, chebNode1D_def, Polynomial.Chebyshev.affineChebyshevZeroNode_def,
    Polynomial.Chebyshev.affineChebyshevZeroNode_def]
  have hr0 : ∀ h : 2 = 1 + 1, ((0 : Fin 2).cast h).rev = 1 := fun _ ↦ by ext; simp
  have hr1 : ∀ h : 2 = 1 + 1, ((1 : Fin 2).cast h).rev = 0 := fun _ ↦ by ext; simp
  rw [hr0, hr1]; linear_combination ((b - a) / 2) * hsum'

private lemma sum_fin_pow_one (f : Fin (2 ^ 1) → ℝ) : (∑ x, f x) = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma clusterBasis_one_dim_two_injective {n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin 1)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → Box 1) {σ : Node} (hbox : (boxOf σ).lo 0 < (boxOf σ).hi 0)
    {r₀ r₁ : Fin (T.indexSet σ).card} (hne : clusterPoints X T σ r₀ 0 ≠ clusterPoints X T σ r₁ 0)
    {v : Fin (2 ^ 1) → ℝ} (hv : clusterBasis X T boxOf 2 two_pos σ *ᵥ v = 0) : v = 0 := by
  let L₀ := lagrangePoly1D ((boxOf σ).lo 0) ((boxOf σ).hi 0) 2 two_pos 0
  let L₁ := lagrangePoly1D ((boxOf σ).lo 0) ((boxOf σ).hi 0) 2 two_pos 1
  let P : Polynomial ℝ := Polynomial.C (v 0) * L₀ + Polynomial.C (v 1) * L₁
  have hdeg0 : L₀.natDegree ≤ 1 := Nat.lt_succ_iff.mp
    (natDegree_lagrangePoly1D_lt ((boxOf σ).lo 0) ((boxOf σ).hi 0) 2 two_pos 0)
  have hdeg1 : L₁.natDegree ≤ 1 := Nat.lt_succ_iff.mp
    (natDegree_lagrangePoly1D_lt ((boxOf σ).lo 0) ((boxOf σ).hi 0) 2 two_pos 1)
  have hdegP : P.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hdeg0)
      ((Polynomial.natDegree_C_mul_le _ _).trans hdeg1))
  have heval : ∀ r : Fin (T.indexSet σ).card, P.eval (clusterPoints X T σ r 0) = 0 := fun r ↦ by
    have hr := congrFun hv r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
    rw [sum_fin_pow_one, clusterBasis_apply, clusterBasis_apply, colMajorEquivConst_one_symm 0,
      colMajorEquivConst_one_symm 1, boxLagrangePoly_def, boxLagrangePoly_def, Fin.prod_univ_one,
      Fin.prod_univ_one] at hr
    simp only [P, L₀, L₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; linarith
  have hzero : ∀ x : ℝ, P.eval x = 0 := fun x ↦
    (affine_poly_const_of_eval_eq hdegP hne ((heval r₀).trans (heval r₁).symm) x).trans (heval r₀)
  ext c; fin_cases c
  · have h0 := hzero (chebNode1D ((boxOf σ).lo 0) ((boxOf σ).hi 0) 2 two_pos 0)
    simp only [P, L₀, L₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      lagrangePoly1D_eval_node hbox 2 two_pos] at h0; simpa using h0
  · have h1 := hzero (chebNode1D ((boxOf σ).lo 0) ((boxOf σ).hi 0) 2 two_pos 1)
    simp only [P, L₀, L₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      lagrangePoly1D_eval_node hbox 2 two_pos] at h1; simpa using h1

/-- **Counterexample and repaired identity for `lem:transfer`** (`main_draft.tex`, line 507 and
lines 1702–1705): on `d = 1, lmax = 1, n = 4, pₛ = 2` with `X = ![0, 1/4, 3/4, 1]` on `[0, 1]`
satisfying all standing containment and cluster-occupancy assumptions, the literal entry display
$[\mathbf{E}_{\sigma', 1}]_{i, j} = \ell_i^{(B_\sigma)}(\eta_j^{(B_{\sigma'})})$ fails to satisfy
$\mathbf{\Gamma}_{\sigma'} \mathbf{U}_\sigma = \mathbf{U}_{\sigma'} \mathbf{E}_{\sigma'}$, whereas
the repaired `transferMat` (`lem_transfer_bisectClusterTree`) holds on the exact same instance. -/
theorem errata_lem_transfer_literal_counterexample :
    let B := Box.cube 0 1 zero_le_one 1
    let X : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ WithLp.toLp 2 fun _ ↦ (![0, 1 / 4, 3 / 4, 1] : Fin 4 → ℝ) i
    let T := bisectClusterTree 1 X B
    let σ := DyadicNode.root 1 1
    let σ' : DyadicNode 1 1 := ⟨1, le_rfl, Fin.snoc σ.path (fun _ ↦ 0)⟩
    let literalTransferFactor : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ (lagrangePoly1D 0 1 2 two_pos i).eval (chebNode1D 0 (1 / 2) 2 two_pos j)
    let literalTransferMat : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ :=
      (Matrix.kroneckerFin (fun _ : Fin 1 ↦ literalTransferFactor)).submatrix
        (finCongr (by simp)) (finCongr (by simp))
    (∀ i : Fin 4, X i ∈ B.toSet) ∧ leafBound 4 1 1 = 2 ∧ (2 : ℝ) ≤ leafBound 4 1 1 ∧
    (∀ ν : DyadicNode 1 1, ((T.indexSet ν).card : ℝ) ≤ 4 / (2 : ℝ) ^ ν.level) ∧
    σ' ∈ T.children σ ∧
    rowSelectMat T σ σ' * clusterBasis X T (fun ν ↦ ν.boxOf B) 2 two_pos σ ≠
      clusterBasis X T (fun ν ↦ ν.boxOf B) 2 two_pos σ' * literalTransferMat ∧
    rowSelectMat T σ σ' * clusterBasis X T (fun ν ↦ ν.boxOf B) 2 two_pos σ =
      clusterBasis X T (fun ν ↦ ν.boxOf B) 2 two_pos σ' *
        transferMat (fun ν ↦ ν.boxOf B) 2 two_pos σ σ' := by
  intro B X T σ σ' literalTransferFactor literalTransferMat
  have hX : ∀ i : Fin 4, X i ∈ B.toSet := fun i ↦ by
    rw [Box.mem_toSet]; intro k; fin_cases i <;> simp [B, X] <;> norm_num
  have hlb : leafBound 4 1 1 = 2 := by rw [leafBound_def]; norm_num
  have hchild : σ' ∈ T.children σ := by
    rw [ClusterTree.bisectClusterTree_children, ClusterTree.mem_bisectChildren_iff]
    exact ⟨one_pos, fun _ ↦ 0, rfl⟩
  have hset_σ' : T.indexSet σ' = {0, 1} := by
    have hpath : σ'.path = Fin.snoc (Fin.elim0 : Fin 0 → Fin 1 → Fin 2) (fun _ ↦ 0) := rfl
    ext i; rw [ClusterTree.bisectClusterTree_indexSet, ClusterTree.mem_bisectIndexSet, hpath,
      Box.iterBisectMem_snoc, Box.iterBisectMem_zero, Box.iterBisect_zero, Box.bisectMem_def]
    fin_cases i <;> simp [B, X] <;> norm_num
  have hocc : ∀ ν : DyadicNode 1 1, ((T.indexSet ν).card : ℝ) ≤ 4 / (2 : ℝ) ^ ν.level := by
    rintro ⟨lev, hle, path⟩; interval_cases lev
    · have hle4 : ((T.indexSet ⟨0, hle, path⟩).card : ℝ) ≤ 4 := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
      simpa using hle4
    · by_cases hp : path 0 0 = 0
      · have heq : (⟨1, hle, path⟩ : DyadicNode 1 1) = σ' :=
          DyadicNode.ext rfl fun j ↦ by ext k; fin_cases j; fin_cases k; exact congrArg Fin.val hp
        rw [heq, hset_σ']; norm_num
      · have hsub : T.indexSet ⟨1, hle, path⟩ ⊆ {2, 3} := fun i hi ↦ by
          have hp1 : path 0 0 = 1 := by have := (path 0 0).2; omega
          have hp_eq : path = Fin.snoc (fun j : Fin 0 ↦ Fin.elim0 j) (fun _ ↦ 1) := by
            ext j k; fin_cases j; fin_cases k; exact congrArg Fin.val hp1
          rw [ClusterTree.bisectClusterTree_indexSet, ClusterTree.mem_bisectIndexSet] at hi
          dsimp only at hi
          rw [hp_eq, Box.iterBisectMem_snoc, Box.iterBisect_zero, Box.bisectMem_def] at hi
          have hi0 := hi.2 0; fin_cases i <;> simp [B, X] at hi0 ⊢ <;> linarith
        have hr : ((T.indexSet ⟨1, hle, path⟩).card : ℝ) ≤ 2 := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (by decide)
        linarith
  have hpos := lem_transfer_bisectClusterTree X (fun _ ↦ zero_lt_one) 2 two_pos hchild
  refine ⟨hX, hlb, by linarith, hocc, hchild, ?_, hpos⟩
  intro hbad; rw [hpos] at hbad
  obtain ⟨r₀, hr₀⟩ := (mem_indexSet_iff_exists_clusterIndexEmb T σ').mp
    (by rw [hset_σ']; simp : (0 : Fin 4) ∈ T.indexSet σ')
  obtain ⟨r₁, hr₁⟩ := (mem_indexSet_iff_exists_clusterIndexEmb T σ').mp
    (by rw [hset_σ']; simp : (1 : Fin 4) ∈ T.indexSet σ')
  have hne_pts : clusterPoints X T σ' r₀ 0 ≠ clusterPoints X T σ' r₁ 0 := by
    rw [clusterPoints_apply, clusterPoints_apply, hr₀, hr₁]; simp [X]
  have hdiff_zero : (transferMat (fun ν ↦ ν.boxOf B) 2 two_pos σ σ' - literalTransferMat) *ᵥ
      (fun _ ↦ 1) = 0 := by
    refine clusterBasis_one_dim_two_injective X T (fun ν ↦ ν.boxOf B)
      (dyadicNode_boxOf_lo_lt_hi (fun _ ↦ zero_lt_one) σ' 0) hne_pts ?_
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hbad,
      sub_self]
  have hc0 := congrFun hdiff_zero (colMajorEquivConst 1 2 (fun _ ↦ 0))
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← (colMajorEquivConst 1 2).sum_comp] at hc0
  simp only [mul_one, Matrix.sub_apply] at hc0
  have htr_sum : (∑ idx : Fin 1 → Fin 2, transferMat (fun ν ↦ ν.boxOf B) 2 two_pos σ σ'
      (colMajorEquivConst 1 2 (fun _ ↦ 0)) (colMajorEquivConst 1 2 idx)) = 1 := by
    have h1 := sum_lagrangePoly1D_eq_one (a := (σ.boxOf B).lo 0) (b := (σ.boxOf B).hi 0)
      (by simp [σ, B]) 2 two_pos (chebNode1D ((σ'.boxOf B).lo 0) ((σ'.boxOf B).hi 0) 2 two_pos 0)
    rw [Fin.sum_univ_two] at h1
    rw [sum_fin1_fin2, transferMat_apply_colMajor, transferMat_apply_colMajor, Fin.prod_univ_one,
      Fin.prod_univ_one, transferFactor_apply, transferFactor_apply, h1]
  have hlit_entry : ∀ b : Fin 2, literalTransferMat (colMajorEquivConst 1 2 (fun _ ↦ 0))
      (colMajorEquivConst 1 2 (fun _ ↦ b)) = literalTransferFactor 0 b := fun b ↦ by
    dsimp only [literalTransferMat]
    rw [Matrix.submatrix_apply, colMajorEquivConst_apply, colMajorEquivConst_apply]
    change Matrix.kroneckerFin (fun _ : Fin 1 ↦ literalTransferFactor)
      (Fin.cast (by simp) (Fin.cast (by simp)
        (Matrix.colMajorEquiv (fun _ : Fin 1 ↦ 2) (fun _ ↦ 0))))
      (Fin.cast (by simp) (Fin.cast (by simp)
        (Matrix.colMajorEquiv (fun _ : Fin 1 ↦ 2) (fun _ ↦ b)))) = _
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Matrix.kroneckerFin_apply_colMajorEquiv,
      Matrix.modeKronOp_apply, Fin.prod_univ_one]
  rw [Finset.sum_sub_distrib, htr_sum, sum_fin1_fin2, hlit_entry 0, hlit_entry 1] at hc0
  let L₀ := lagrangePoly1D 0 1 2 two_pos 0
  have hdeg0 : L₀.natDegree ≤ 1 :=
    Nat.lt_succ_iff.mp (natDegree_lagrangePoly1D_lt 0 1 2 two_pos 0)
  have he0 : L₀.eval (chebNode1D 0 1 2 two_pos 0) = 1 := by
    simp [L₀, lagrangePoly1D_eval_node zero_lt_one 2 two_pos]
  have he1 : L₀.eval (chebNode1D 0 1 2 two_pos 1) = 0 := by
    simp [L₀, lagrangePoly1D_eval_node zero_lt_one 2 two_pos]
  have hmid1 : 2 * L₀.eval (1 / 2) = 1 := by
    have hm := affine_poly_eval_midpoint hdeg0 (chebNode1D 0 1 2 two_pos 0)
      (chebNode1D 0 1 2 two_pos 1)
    rw [chebNode1D_two_sum 0 1, show (0 + 1 : ℝ) / 2 = 1 / 2 by norm_num] at hm; linarith
  have hmid2 : 2 * L₀.eval (1 / 4) = 1 := by
    have hm := affine_poly_eval_midpoint hdeg0 (chebNode1D 0 (1 / 2) 2 two_pos 0)
      (chebNode1D 0 (1 / 2) 2 two_pos 1)
    rw [chebNode1D_two_sum 0 (1 / 2), show (0 + 1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hm
    simp only [literalTransferFactor, Matrix.of_apply] at hc0
    change 1 - (L₀.eval (chebNode1D 0 (1 / 2) 2 two_pos 0) +
      L₀.eval (chebNode1D 0 (1 / 2) 2 two_pos 1)) = 0 at hc0; linarith
  have hconst := affine_poly_const_of_eval_eq hdeg0 (by norm_num : (1 / 4 : ℝ) ≠ 1 / 2)
    (by linarith : L₀.eval (1 / 4) = L₀.eval (1 / 2)) (chebNode1D 0 1 2 two_pos 0)
  linarith

private lemma finProd_cast_left {m m' r : ℕ} (hm : m = m') (s : Fin m') (α : Fin r) :
    finProdFinEquiv.symm ((finCongr (congrArg (· * r) hm)).symm (finProdFinEquiv (s, α))) =
      (Fin.cast hm.symm s, α) := by subst hm; simp

private lemma finProd_cast_right {r m m' : ℕ} (hm : m = m') (β : Fin r) (s : Fin m') :
    finProdFinEquiv.symm ((finCongr (congrArg (r * ·) hm)).symm (finProdFinEquiv (β, s))) =
      (β, Fin.cast hm.symm s) := by subst hm; simp

/-- **Counterexample and repaired identity for `eqn:ff_h2_approx` and Section 4.5.2**
(`main_draft.tex`, lines 619 and 845): on `d = 1, dθ = 1, lmax = 2, n = 8, pₛ = 2, pθ = 1` with
`B = [0, 1]`, `Bθ = [1/4, 1]`, uniform 8-point cloud (`leafBound 8 1 2 = 2`), a genuine far-field
block `b ∈ farFieldBlocks B (Real.sqrt 1)`, and a 3-way `TTDecomposition` `T` with rank profile
`(1, 2, 2, 1)` (so `(pttkRightMatTranspose T)ᵀ` (`R_b`) is `2 × 2` and the untransposed products
are dimensionally conformable), both the untransposed block product in line 619 and the
untransposed coupling MVM in line 845 fail, whereas `offlinePhase3_eq` with
`pttkRightMatTranspose T` (`R_bᵀ`) holds on the same instance. -/
theorem errata_ff_h2_approx_untransposed_counterexample :
    let B := Box.cube 0 1 zero_le_one 1
    let Bθ := Box.cube (1 / 4) 1 (by norm_num) 1
    let η := Real.sqrt 1
    let ranks : Fin (deltaDim 1 1 + 1) → ℕ :=
      fun k ↦ match k.1 with | 0 => 1 | 1 => 2 ^ 1 | 2 => 2 ^ 1 | _ => 1
    ∃ (X : Fin 8 → EuclideanSpace ℝ (Fin 1)) (b : DyadicNode 1 2 × DyadicNode 1 2)
      (T : TensorTrain.TTDecomposition (deltaDim 1 1) (pttkModeDims 1 1 2 1) ranks ℝ)
      (θ : EuclideanSpace ℝ (Fin 1)) (xhat : Fin (2 ^ 1) → ℝ),
      let Ttree := bisectClusterTree 2 X B
      (∀ i : Fin 8, X i ∈ B.toSet) ∧ leafBound 8 1 2 = 2 ∧
      (∀ σ : DyadicNode 1 2, σ.level = 2 → ((Ttree.indexSet σ).card : ℝ) ≤ 2) ∧
      b ∈ farFieldBlocks (lmax := 2) B η ∧
      ranks 0 = 1 ∧ ranks (Fin.last (deltaDim 1 1)) = 1 ∧ θ ∈ Bθ.toSet ∧
      clusterBasis X Ttree (fun ν ↦ ν.boxOf B) 2 two_pos b.1 *
          (pttkLeftMat T * pttkOnlineParamMat T Bθ one_pos θ * (pttkRightMatTranspose T)ᵀ) *
          (clusterBasis X Ttree (fun ν ↦ ν.boxOf B) 2 two_pos b.2)ᵀ ≠
        offlineLeftFactor X Ttree (fun ν ↦ ν.boxOf B) two_pos b.1 T *
          pttkOnlineParamMat T Bθ one_pos θ *
          (offlineRightFactor X Ttree (fun ν ↦ ν.boxOf B) two_pos b.2 T)ᵀ ∧
      (pttkLeftMat T * pttkOnlineParamMat T Bθ one_pos θ * (pttkRightMatTranspose T)ᵀ) *ᵥ xhat ≠
        (pttkLeftMat T * pttkOnlineParamMat T Bθ one_pos θ * pttkRightMatTranspose T) *ᵥ xhat ∧
      clusterBasis X Ttree (fun ν ↦ ν.boxOf B) 2 two_pos b.1 *
          (pttkLeftMat T * pttkOnlineParamMat T Bθ one_pos θ * pttkRightMatTranspose T) *
          (clusterBasis X Ttree (fun ν ↦ ν.boxOf B) 2 two_pos b.2)ᵀ =
        offlineLeftFactor X Ttree (fun ν ↦ ν.boxOf B) two_pos b.1 T *
          pttkOnlineParamMat T Bθ one_pos θ *
          (offlineRightFactor X Ttree (fun ν ↦ ν.boxOf B) two_pos b.2 T)ᵀ := by
  intro B Bθ η ranks
  let T₀ : TensorTrain.TTDecomposition (deltaDim 1 1) (pttkModeDims 1 1 2 1) ranks ℝ :=
    { cores := fun p α s β ↦ if p.1 = 0 then (if s.1 = β.1 then 1 else 0)
        else if p.1 = 1 then (if α.1 = β.1 then 1 else 0)
        else (if α.1 = 0 ∧ s.1 = 1 then 1 else 0) }
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  refine ⟨witnessPoint1D8, (farFieldNode0 1, farFieldNode2 1), T₀, θ₀, ![0, 1], ?_⟩; dsimp only
  let Ttree := bisectClusterTree 2 witnessPoint1D8 B
  have hlb : leafBound 8 1 2 = 2 := by rw [leafBound_def]; norm_num
  have hocc : ∀ σ : DyadicNode 1 2, σ.level = 2 →
      ((Ttree.indexSet σ).card : ℝ) ≤ 2 := fun σ hσ ↦ by
    have hc : (Ttree.indexSet σ).card = 2 := by
      rw [witnessPoint1D8_indexSet_eq σ hσ, Finset.card_pair]
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    rw [hc]; norm_num
  have hθ : θ₀ ∈ Bθ.toSet := by rw [Box.mem_toSet]; intro k; simp [Bθ, θ₀]; norm_num
  have hL : pttkLeftMat T₀ = 1 := by
    rw [pttkLeftMat_def, pttkLeftPrefix_succ, pttkLeftPrefix_zero]; ext r β
    rw [Matrix.mul_apply, Matrix.one_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, id_eq, coreUnfold2_apply,
      finProd_cast_left (pttkModeDims_left 1 1 2 1 ⟨0, one_pos⟩), Fin.sum_univ_two]
    dsimp only [ranks, T₀]; simp only [Fin.val_cast]
    have hs0 : finProdFinEquiv.symm (0 : Fin (2 * 1)) = (0, 0) := by decide
    have hs1 : finProdFinEquiv.symm (1 : Fin (2 * 1)) = (1, 0) := by decide
    fin_cases r <;> fin_cases β <;> simp [hs0, hs1]
  have hH : pttkOnlineParamMat T₀ Bθ one_pos θ₀ = 1 := by
    rw [pttkOnlineParamMat_def, pttkOnlineParamPrefix_succ, pttkOnlineParamPrefix_zero,
      Matrix.one_mul, pttkParamCoreMat_def]
    have hpv : paramVec Bθ 1 one_pos 0 (θ₀ 0) 0 = 1 := by
      simpa [Fin.sum_univ_one] using sum_lagrangePoly1D_eq_one (a := Bθ.lo 0) (b := Bθ.hi 0)
        (by simp [Bθ]; norm_num) 1 one_pos (θ₀ 0)
    ext α β; rw [coreMode2Contract_apply, Matrix.one_apply]
    refine (Fintype.sum_equiv (finCongr (pttkModeDims_param 1 1 2 1 0)) _
      (fun t : Fin 1 ↦ (if α.1 = β.1 then (1 : ℝ) else 0) * paramVec Bθ 1 one_pos 0 (θ₀ 0) t)
      (fun s ↦ by dsimp [T₀]; rfl)).trans ?_
    rw [Fin.sum_univ_one, hpv, mul_one]; simp [Fin.ext_iff]
  have hRt : ∀ α c : Fin (2 ^ 1),
      pttkRightMatTranspose T₀ α c = if α.1 = 0 ∧ c.1 = 1 then 1 else 0 := by
    intro α c
    rw [pttkRightMatTranspose_def, pttkRightSuffixTranspose_lt T₀ (Nat.zero_le 1) one_pos,
      pttkRightSuffixTranspose_self, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply, id_eq, coreUnfold1_apply,
      finProd_cast_right (pttkModeDims_right 1 1 2 1 ⟨0, one_pos⟩), Equiv.symm_apply_apply,
      Equiv.trans_apply, finCongr_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_two]
    dsimp only [ranks, T₀]; simp only [Fin.val_cast]
    have hs0 : finProdFinEquiv.symm (0 : Fin (1 * 2)) = (0, 0) := by decide
    have hs1 : finProdFinEquiv.symm (1 : Fin (1 * 2)) = (0, 1) := by decide
    fin_cases α <;> fin_cases c <;> simp [hs0, hs1]
  have hphase3 := (offlinePhase3_eq witnessPoint1D8 Ttree (fun ν ↦ ν.boxOf B) Bθ two_pos one_pos
    (farFieldNode0 1) (farFieldNode2 1) T₀ θ₀).symm
  refine ⟨witnessPoint1D8_mem_cube, hlb, hocc,
    by simpa [B, η] using farFieldPair_mem_unitCube le_rfl,
    by dsimp only [ranks]; rw [Fin.val_zero]; rfl,
    by dsimp only [ranks]; rw [Fin.val_last, deltaDim_def]; rfl, hθ, ?_, ?_, hphase3⟩
  · intro hbad_block; rw [offlinePhase3_eq] at hbad_block
    simp only [hL, hH, Matrix.one_mul] at hbad_block
    have hset0 := witnessPoint1D8_indexSet_eq (farFieldNode0 1) rfl
    have hset2 := witnessPoint1D8_indexSet_eq (farFieldNode2 1) rfl
    have hg0 : gridCoord (farFieldNode0 1).path 0 = 0 := by simp [farFieldNode0, gridCoord_two]
    have hg2 : gridCoord (farFieldNode2 1).path 0 = 2 := by simp [farFieldNode2, gridCoord_two]
    obtain ⟨r₀, hr₀⟩ := (mem_indexSet_iff_exists_clusterIndexEmb Ttree (farFieldNode0 1)).mp
      (by rw [hset0]; simp [hg0] : (0 : Fin 8) ∈ Ttree.indexSet (farFieldNode0 1))
    obtain ⟨r₁, hr₁⟩ := (mem_indexSet_iff_exists_clusterIndexEmb Ttree (farFieldNode0 1)).mp
      (by rw [hset0]; simp [hg0] : (1 : Fin 8) ∈ Ttree.indexSet (farFieldNode0 1))
    obtain ⟨s₀, _⟩ := (mem_indexSet_iff_exists_clusterIndexEmb Ttree (farFieldNode2 1)).mp
      (by rw [hset2]; simp [hg2] : (4 : Fin 8) ∈ Ttree.indexSet (farFieldNode2 1))
    have hne_pts : clusterPoints witnessPoint1D8 Ttree (farFieldNode0 1) r₀ 0 ≠
        clusterPoints witnessPoint1D8 Ttree (farFieldNode0 1) r₁ 0 := by
      rw [clusterPoints_apply, clusterPoints_apply, hr₀, hr₁]; simp [witnessPoint1D8]
    let U₁ := clusterBasis witnessPoint1D8 Ttree (fun ν ↦ ν.boxOf B) 2 two_pos (farFieldNode0 1)
    let U₂ := clusterBasis witnessPoint1D8 Ttree (fun ν ↦ ν.boxOf B) 2 two_pos (farFieldNode2 1)
    let e : Fin (Ttree.indexSet (farFieldNode2 1)).card → ℝ := fun s ↦ if s = s₀ then 1 else 0
    let v : Fin (2 ^ 1) → ℝ := U₂ᵀ *ᵥ e
    have hv_sum : v 0 + v 1 = 1 := by
      have hv_eq : ∀ c : Fin (2 ^ 1), v c = U₂ s₀ c := fun c ↦ by
        simp [v, e, Matrix.mulVec, dotProduct]
      rw [hv_eq 0, hv_eq 1]; dsimp only [U₂]
      have h1 := sum_boxLagrangePoly_eq_one
        (dyadicNode_boxOf_lo_lt_hi (B := B) (fun _ ↦ zero_lt_one) (farFieldNode2 1)) 2 two_pos
        (clusterPoints witnessPoint1D8 Ttree (farFieldNode2 1) s₀)
      rw [sum_fin1_fin2] at h1
      rw [← colMajorEquivConst_one 0, ← colMajorEquivConst_one 1,
        clusterBasis_apply_colMajor, clusterBasis_apply_colMajor, h1]
    have hmul_eq : U₁ *ᵥ ((pttkRightMatTranspose T₀)ᵀ *ᵥ v -
        pttkRightMatTranspose T₀ *ᵥ v) = 0 := by
      have rapp := congrArg (· *ᵥ e) hbad_block; dsimp only [v]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact sub_eq_zero.mpr rapp
    have hw_zero := clusterBasis_one_dim_two_injective witnessPoint1D8 Ttree
      (fun ν ↦ ν.boxOf B) (dyadicNode_boxOf_lo_lt_hi (B := B) (fun _ ↦ zero_lt_one)
        (farFieldNode0 1) 0) hne_pts hmul_eq
    have hw0 := congrFun hw_zero 0; have hw1 := congrFun hw_zero 1
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, sum_fin_pow_one,
      Matrix.transpose_apply, hRt] at hw0 hw1
    norm_num at hw0 hw1; linarith
  · intro hbad_vec; simp only [hL, hH, Matrix.one_mul] at hbad_vec
    have h0 := congrFun hbad_vec 0
    simp only [Matrix.mulVec, dotProduct, sum_fin_pow_one, Matrix.transpose_apply, hRt] at h0
    norm_num at h0

/-- **Counterexample and repaired bound for the proof of `lem:ct_estimates`** (`main_draft.tex`,
line 1878 vs. `\label{eq:ct_sum_1}` on line 1871): for `d = 3, lmax = 2, n = 64`
(`leafBound 64 3 2 = 1`), the intermediate inequality $2^{d(l_{\max} + 1)} \le 2 n /
C_{\mathrm{leaf}}$ written on line 1878 is false ($512 \not\le 128$), whereas the stated cluster
node count bound `\label{eq:ct_sum_1}` holds ($73 \le 128$). -/
theorem errata_ct_estimates_proof_step_counterexample :
    (1 : ℕ) ≤ 3 ∧ (1 : ℕ) ≤ 64 ∧ leafBound 64 3 2 = 1 ∧ (1 : ℝ) ≤ leafBound 64 3 2 ∧
    ¬ (((2 : ℝ) ^ (3 * (2 + 1))) ≤ 2 * (64 : ℝ) / leafBound 64 3 2) ∧
    Fintype.card (DyadicNode 3 2) = 73 ∧
    (Fintype.card (DyadicNode 3 2) : ℝ) ≤ 2 * (64 : ℝ) / leafBound 64 3 2 := by
  refine ⟨by decide, by decide, witness_leafBound_eq_one, by rw [witness_leafBound_eq_one], ?_,
    ?_, card_dyadicNode_le (by decide) (by decide)⟩
  · rw [witness_leafBound_eq_one]; norm_num
  · rw [ClusterTree.card_dyadicNode]; decide

end Papers.arxiv_2511_03109
