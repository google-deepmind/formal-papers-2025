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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_03109.BlockClusterTree
public import Papers.arxiv_2511_03109.PTTK

/-!
# Cluster Tree Estimates and Translation-Invariant Coupling Counts

Formalization of `main_draft.tex` (`arXiv:2511.03109v2`,
*Parametric Hierarchical Matrix Approximations to Kernel Matrices*), Section 3.3, Section 5.2,
and Section 8.5.1, under standard Lean axioms:

1. **Uniformity leaf bound and logarithmic depth bounds**: `leafBound`, `div_leafBound_eq`,
   `two_pow_mul_le_of_one_le_leafBound`, `one_le_of_one_le_leafBound`,
   `level_le_logb_two_pow_of_one_le_leafBound`, `level_le_logb_two_of_one_le_leafBound`, and
   `one_le_leafBound_of_leaf_occupancy`.
2. **Cluster tree and block cluster tree estimates**: `card_dyadicNode_le`, `sum_clusterSize_eq`,
   `sum_leaves_clusterSize_eq`, `sum_clusterSize_le_logb_two_pow`, `sum_clusterSize_le_logb_two`,
   `card_farField_fiber_le`, `card_nearField_fiber_le`, `card_farFieldBlocks_le`,
   `sum_farField_clusterSize_fst_le`, `sum_farField_clusterSize_snd_le`, and
   `card_nearFieldBlocks_le`.
3. **Translation-invariant far-field coupling count**:
   `gridOffset`, `chebNode1D_add_right`, `pttkTensor_eq_of_gridOffset_eq`,
   `uniqueFarFieldCouplingCount`, `exists_finset_pttkTensor_card_le`,
   `uniqueFarFieldCouplingCount_le`, `uniqueFarFieldCouplingCount_le_defaultEta`,
   `uniqueFarFieldCouplingCount_le_logb_two_pow`, and `uniqueFarFieldCouplingCount_le_logb_two`.

## Main declarations

* `Papers.arxiv_2511_03109.leafBound`,
  `Papers.arxiv_2511_03109.one_le_leafBound_of_leaf_occupancy`,
  `Papers.arxiv_2511_03109.card_dyadicNode_le`,
  `Papers.arxiv_2511_03109.sum_clusterSize_eq`,
  `Papers.arxiv_2511_03109.sum_leaves_clusterSize_eq`,
  `Papers.arxiv_2511_03109.sum_clusterSize_le_logb_two_pow`,
  `Papers.arxiv_2511_03109.sum_clusterSize_le_logb_two`.
* `Papers.arxiv_2511_03109.card_farFieldBlocks_le`,
  `Papers.arxiv_2511_03109.sum_farField_clusterSize_fst_le`,
  `Papers.arxiv_2511_03109.sum_farField_clusterSize_snd_le`,
  `Papers.arxiv_2511_03109.card_nearFieldBlocks_le`.
* `Papers.arxiv_2511_03109.gridOffset`,
  `Papers.arxiv_2511_03109.pttkTensor_eq_of_gridOffset_eq`,
  `Papers.arxiv_2511_03109.uniqueFarFieldCouplingCount`,
  `Papers.arxiv_2511_03109.exists_finset_pttkTensor_card_le`,
  `Papers.arxiv_2511_03109.uniqueFarFieldCouplingCount_le`,
  `Papers.arxiv_2511_03109.uniqueFarFieldCouplingCount_le_logb_two`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 3.3 (line 397) and Section 8.5.1: `leafBound`, `one_le_leafBound_of_leaf_occupancy`,
  `card_dyadicNode_le`, `sum_clusterSize_eq`, `sum_leaves_clusterSize_eq`,
  `sum_clusterSize_le_logb_two_pow`, `sum_clusterSize_le_logb_two`, `card_farField_fiber_le`,
  `card_nearField_fiber_le`, `card_farFieldBlocks_le`, `sum_farField_clusterSize_fst_le`,
  `sum_farField_clusterSize_snd_le`, `card_nearFieldBlocks_le`.
* Section 5.2 (`\label{ssec:translation_invariance}`, lines 936–944): `gridOffset`,
  `pttkTensor_eq_of_gridOffset_eq`, `uniqueFarFieldCouplingCount`,
  `exists_finset_pttkTensor_card_le`, `uniqueFarFieldCouplingCount_le`,
  `uniqueFarFieldCouplingCount_le_logb_two`.

## Formalization Notes

In `main_draft.tex` (`arXiv:2511.03109v2`, line 1878), the proof of `\label{lem:ct_estimates}`
writes the intermediate inequality $2^{d(l_{\max} + 1)} \le 2 n / C_{\mathrm{leaf}}$, which does
not hold for $d \ge 2$ since $2 n / C_{\mathrm{leaf}} = 2 \cdot 2^{d l_{\max}}$; however,
`\label{eq:ct_sum_1}` itself holds for all $d \ge 1$ via $(2^{d(l_{\max} + 1)} - 1) / (2^d - 1)
\le 2 \cdot 2^{d l_{\max}}$.
-/

public section

namespace Papers.arxiv_2511_03109

/-! ### 1. Uniformity Leaf Bound and Logarithmic Depth Estimates -/

/-- Uniformity leaf bound $C_{\mathrm{leaf}} = n / 2^{d l_{\max}}$ (`main_draft.tex`, line 397
with $k_0 = 1$, and line 1877). -/
noncomputable def leafBound (n d lmax : ℕ) : ℝ := (n : ℝ) / (2 : ℝ) ^ (d * lmax)

/-- Definitional expansion of `leafBound`. -/
theorem leafBound_def (n d lmax : ℕ) :
    leafBound n d lmax = (n : ℝ) / (2 : ℝ) ^ (d * lmax) := by rfl

/-- Nonnegativity of `leafBound`. -/
theorem leafBound_nonneg (n d lmax : ℕ) : 0 ≤ leafBound n d lmax := by
  rw [leafBound_def]; positivity

/-- Strict positivity of `leafBound` when `1 ≤ n`. -/
theorem leafBound_pos {n : ℕ} (hn : 1 ≤ n) (d lmax : ℕ) : 0 < leafBound n d lmax := by
  rw [leafBound_def]; have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity

/-- Exact inversion identity $n / C_{\mathrm{leaf}} = 2^{d l_{\max}}$ when `n ≠ 0`
(`main_draft.tex`, line 1877). -/
theorem div_leafBound_eq_of_ne_zero {n : ℕ} (hn : n ≠ 0) (d lmax : ℕ) :
    (n : ℝ) / leafBound n d lmax = (2 : ℝ) ^ (d * lmax) := by
  rw [leafBound_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpow_ne : ((2 : ℝ) ^ (d * lmax)) ≠ 0 := by positivity
  field_simp

/-- Exact inversion identity $n / C_{\mathrm{leaf}} = 2^{d l_{\max}}$ when `1 ≤ n`. -/
theorem div_leafBound_eq {n : ℕ} (hn : 1 ≤ n) (d lmax : ℕ) :
    (n : ℝ) / leafBound n d lmax = (2 : ℝ) ^ (d * lmax) :=
  div_leafBound_eq_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) d lmax

/-- Leaf-count inequality $2^{d l_{\max}} \le n$ when $1 \le C_{\mathrm{leaf}}$. -/
theorem two_pow_mul_le_of_one_le_leafBound {n d lmax : ℕ} (hleaf : 1 ≤ leafBound n d lmax) :
    (2 : ℝ) ^ (d * lmax) ≤ (n : ℝ) := by
  rwa [leafBound_def, one_le_div (by positivity)] at hleaf

/-- Point-count positivity $1 \le n$ when $1 \le C_{\mathrm{leaf}}$. -/
theorem one_le_of_one_le_leafBound {n d lmax : ℕ} (hleaf : 1 ≤ leafBound n d lmax) :
    1 ≤ n :=
  Nat.one_le_cast.mp
    ((one_le_pow₀ (by norm_num)).trans (two_pow_mul_le_of_one_le_leafBound hleaf))

/-- Base-$2^d$ logarithmic bound $l_{\max} \le \log_{2^d}(n)$ when $1 \le d$ and
$1 \le C_{\mathrm{leaf}}$ (`main_draft.tex`, line 1881). -/
theorem level_le_logb_two_pow_of_one_le_leafBound {n d lmax : ℕ} (hd : 1 ≤ d)
    (hleaf : 1 ≤ leafBound n d lmax) : (lmax : ℝ) ≤ Real.logb ((2 : ℝ) ^ d) (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (one_le_of_one_le_leafBound hleaf)
  have hb_gt : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
  rw [Real.le_logb_iff_rpow_le hb_gt hn_pos, Real.rpow_natCast, ← pow_mul]
  exact two_pow_mul_le_of_one_le_leafBound hleaf

/-- Monotonicity $\log_{2^d}(n) \le \log_2(n)$ for $1 \le d$ and $1 \le n$. -/
theorem logb_two_pow_le_logb_two {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    Real.logb ((2 : ℝ) ^ d) (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  rw [Real.logb, Real.logb, Real.log_pow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  exact div_le_div_of_nonneg_left (Real.log_nonneg (Nat.one_le_cast.mpr hn)) hlog2 (by nlinarith)

/-- Base-$2$ logarithmic bound $l_{\max} \le \log_2(n)$ when $1 \le d$ and
$1 \le C_{\mathrm{leaf}}$. -/
theorem level_le_logb_two_of_one_le_leafBound {n d lmax : ℕ} (hd : 1 ≤ d)
    (hleaf : 1 ≤ leafBound n d lmax) : (lmax : ℝ) ≤ Real.logb 2 (n : ℝ) :=
  (level_le_logb_two_pow_of_one_le_leafBound hd hleaf).trans
    (logb_two_pow_le_logb_two hd (one_le_of_one_le_leafBound hleaf))

/-! ### 2. Cluster Tree Cardinality and Occupancy Estimates (`lem:ct_estimates`) -/

private lemma sum_geom_le_two_mul_pow {m : ℕ} (hm : 2 ≤ m) (lmax : ℕ) :
    ∑ l ∈ Finset.range (lmax + 1), m ^ l ≤ 2 * m ^ lmax := by
  induction lmax with
  | zero => simp
  | succ l ih =>
      calc ∑ k ∈ Finset.range (l + 1 + 1), m ^ k
          = (∑ k ∈ Finset.range (l + 1), m ^ k) + m ^ (l + 1) := Finset.sum_range_succ _ (l + 1)
        _ ≤ 2 * m ^ l + m * m ^ l := by rw [pow_succ']; exact Nat.add_le_add_right ih _
        _ = (2 + m) * m ^ l := by ring
        _ ≤ (m + m) * m ^ l := Nat.mul_le_mul_right _ (Nat.add_le_add_right hm m)
        _ = 2 * m ^ (l + 1) := by rw [pow_succ']; ring

/-- Cluster tree node count bound $\sum_{\sigma \in \mathcal{T}_I} 1 \le 2 n / C_{\mathrm{leaf}}$
(`\label{eq:ct_sum_1}` in `\label{lem:ct_estimates}`, `main_draft.tex`, line 1871). -/
theorem card_dyadicNode_le {n d lmax : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (Fintype.card (ClusterTree.DyadicNode d lmax) : ℝ) ≤ 2 * (n : ℝ) / leafBound n d lmax := by
  rw [mul_div_assoc, div_leafBound_eq hn d lmax]
  have hnat : Fintype.card (ClusterTree.DyadicNode d lmax) ≤ 2 * 2 ^ (d * lmax) := by
    rw [ClusterTree.card_dyadicNode, pow_mul]
    exact sum_geom_le_two_mul_pow (by calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by positivity) hd) lmax
  exact_mod_cast hnat

/-- Exact cluster occupancy sum $\sum_{\sigma \in \mathcal{T}_I} n_\sigma = (l_{\max} + 1) n$
when all points of `X` lie in `B.toSet` (`main_draft.tex`, line 1881). -/
theorem sum_clusterSize_eq {d lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (hX : ∀ i : Fin n, X i ∈ B.toSet) :
    ∑ σ : ClusterTree.DyadicNode d lmax,
      ((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card = (lmax + 1) * n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : ClusterTree.DyadicNode d lmax ↦ σ.level)
    (t := Finset.range (lmax + 1)) (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le σ.le_lmax))]
  have hfib : ∀ l ∈ Finset.range (lmax + 1),
      (∑ σ ∈ Finset.univ.filter (fun σ : ClusterTree.DyadicNode d lmax ↦ σ.level = l),
        ((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card) = n := fun l hl ↦
    ClusterTree.sum_card_indexSet_at_level_bisectClusterTree lmax X B
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hX
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact leaf cluster occupancy sum $\sum_{\sigma \in \mathcal{L}(\mathcal{T}_I)} n_\sigma = n$
when all points of `X` lie in `B.toSet`. -/
theorem sum_leaves_clusterSize_eq {d lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (hX : ∀ i : Fin n, X i ∈ B.toSet) :
    (∑ σ ∈ (ClusterTree.bisectClusterTree lmax X B).leaves,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ)) = n := by
  rw [ClusterTree.leaves_bisectClusterTree]
  exact_mod_cast ClusterTree.sum_card_indexSet_at_level_bisectClusterTree lmax X B le_rfl hX

/-- Under the leaf-occupancy bound $n_\sigma \le C_{\mathrm{leaf}}$ across all leaves
$\sigma \in \mathcal{L}(\mathcal{T}_I)$ (`main_draft.tex`, line 397), any non-empty point cloud
(`1 ≤ n`) contained in `B.toSet` satisfies `1 ≤ leafBound n d lmax`. -/
theorem one_le_leafBound_of_leaf_occupancy {d lmax n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (hX : ∀ i : Fin n, X i ∈ B.toSet)
    (hocc : ∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n d lmax) :
    1 ≤ leafBound n d lmax := by
  have hsum := ClusterTree.sum_card_indexSet_at_level_bisectClusterTree lmax X B le_rfl hX
  obtain ⟨σ, hσ_mem, hσ_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ Nat.pos_iff_ne_zero.mp hn)
  have hcard : (1 : ℝ) ≤ (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) :=
    Nat.one_le_cast.mpr (Nat.pos_iff_ne_zero.mpr hσ_ne)
  exact hcard.trans (hocc σ (Finset.mem_filter.mp hσ_mem).2)

/-- Base-$2^d$ cluster occupancy sum bound
$\sum_{\sigma \in \mathcal{T}_I} n_\sigma \le (\log_{2^d}(n) + 1) n$
(`\label{lem:ct_estimates}`, `main_draft.tex`, line 1881). -/
theorem sum_clusterSize_le_logb_two_pow {d lmax n : ℕ} (hd : 1 ≤ d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (hleaf : 1 ≤ leafBound n d lmax) :
    (∑ σ : ClusterTree.DyadicNode d lmax,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ)) ≤
      (Real.logb ((2 : ℝ) ^ d) n + 1) * n := by
  have hsum : (∑ σ : ClusterTree.DyadicNode d lmax,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ)) =
      ((lmax : ℝ) + 1) * n := by
    exact_mod_cast sum_clusterSize_eq X B hX
  rw [hsum]; gcongr; exact level_le_logb_two_pow_of_one_le_leafBound hd hleaf

/-- Base-$2$ cluster occupancy sum bound
$\sum_{\sigma \in \mathcal{T}_I} n_\sigma \le (\log_2(n) + 1) n$
(`\label{eq:ct_sum_n_sigma}` in `\label{lem:ct_estimates}`, `main_draft.tex`, line 1872). -/
theorem sum_clusterSize_le_logb_two {d lmax n : ℕ} (hd : 1 ≤ d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (hleaf : 1 ≤ leafBound n d lmax) :
    (∑ σ : ClusterTree.DyadicNode d lmax,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ)) ≤
      (Real.logb 2 n + 1) * n := by
  have hsum : (∑ σ : ClusterTree.DyadicNode d lmax,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ)) =
      ((lmax : ℝ) + 1) * n := by
    exact_mod_cast sum_clusterSize_eq X B hX
  rw [hsum]; gcongr; exact level_le_logb_two_of_one_le_leafBound hd hleaf

/-! ### 3. Block Cluster Tree Cardinality and Occupancy Estimates (`lem:bc_estimates`) -/

private lemma card_filter_fst_le_blockPartners {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {S : Finset (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax)}
    (hS : S ⊆ blockTreeNodes B η) (σ : ClusterTree.DyadicNode d lmax) :
    (S.filter fun b ↦ b.1 = σ).card ≤ (blockPartners B η σ).card := by
  refine Finset.card_le_card_of_injOn Prod.snd (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hb
    rw [Finset.mem_coe, mem_blockPartners_iff, ← hb.2]; exact hS hb.1
  · rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
    exact Prod.ext (hb₁.2.trans hb₂.2.symm) heq

private lemma sum_fst_le_mul_sum {α : Type*} [DecidableEq α]
    (S : Finset (α × α)) (U : Finset α) (hU : ∀ b ∈ S, b.1 ∈ U)
    (C : ℕ) (hC : ∀ a ∈ U, (S.filter fun b ↦ b.1 = a).card ≤ C) (f : α → ℕ) :
    ∑ b ∈ S, f b.1 ≤ C * ∑ a ∈ U, f a := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hU, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [Finset.sum_congr rfl (fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]), Finset.sum_const,
    smul_eq_mul]
  exact Nat.mul_le_mul_right (f a) (hC a ha)

/-- For any fixed cluster $\sigma \in \mathcal{T}_I$, the number of far-field blocks
$\sigma \times \tau \in A_{\mathcal{T}_{I \times I}}$ is at most `sparsityConstant B η`
(`main_draft.tex`, line 1902). -/
theorem card_farField_fiber_le {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (σ : ClusterTree.DyadicNode d lmax) :
    ((farFieldBlocks (lmax := lmax) B η).filter fun b ↦ b.1 = σ).card ≤
      sparsityConstant (lmax := lmax) B η :=
  (card_filter_fst_le_blockPartners (farFieldBlocks_subset_blockTreeNodes B η) σ).trans
    (card_blockPartners_le_sparsityConstant B η σ)

/-- For any fixed cluster $\sigma \in \mathcal{T}_I$, the number of near-field blocks
$\sigma \times \tau \in D_{\mathcal{T}_{I \times I}}$ is at most `sparsityConstant B η`
(`main_draft.tex`, line 1904). -/
theorem card_nearField_fiber_le {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (σ : ClusterTree.DyadicNode d lmax) :
    ((nearFieldBlocks (lmax := lmax) B η).filter fun b ↦ b.1 = σ).card ≤
      sparsityConstant (lmax := lmax) B η :=
  (card_filter_fst_le_blockPartners (nearFieldBlocks_subset_blockTreeNodes B η) σ).trans
    (card_blockPartners_le_sparsityConstant B η σ)

/-- Far-field block count estimate
$\sum_{\sigma \times \tau \in A_{\mathcal{T}_{I \times I}}} 1 \le 2 C_{\mathrm{sp}} n /
C_{\mathrm{leaf}}$ (`\label{eqn:estimates:a}` in `\label{lem:bc_estimates}`, `main_draft.tex`,
lines 1890–1891). -/
theorem card_farFieldBlocks_le {n d lmax : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (B : ClusterTree.Box d) (η : ℝ) :
    ((farFieldBlocks (lmax := lmax) B η).card : ℝ) ≤
      2 * (sparsityConstant (lmax := lmax) B η : ℝ) * n / leafBound n d lmax := by
  have hnat : (farFieldBlocks (lmax := lmax) B η).card ≤
      sparsityConstant (lmax := lmax) B η * Fintype.card (ClusterTree.DyadicNode d lmax) := by
    simpa using sum_fst_le_mul_sum (farFieldBlocks (lmax := lmax) B η) Finset.univ
      (fun _ _ ↦ Finset.mem_univ _) (sparsityConstant (lmax := lmax) B η)
      (fun σ _ ↦ card_farField_fiber_le B η σ) (fun _ ↦ 1)
  have h1 : ((farFieldBlocks (lmax := lmax) B η).card : ℝ) ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) *
        Fintype.card (ClusterTree.DyadicNode d lmax) := by
    exact_mod_cast hnat
  exact (h1.trans (mul_le_mul_of_nonneg_left (card_dyadicNode_le (lmax := lmax) hd hn)
    (Nat.cast_nonneg _))).trans_eq (by ring)

private lemma sum_farField_clusterSize_fst_le_mul_sum {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) :
    ∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card ≤
      sparsityConstant (lmax := lmax) B η * ∑ σ : ClusterTree.DyadicNode d lmax,
        ((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card := by
  simpa using sum_fst_le_mul_sum (farFieldBlocks (lmax := lmax) B η) Finset.univ
    (fun _ _ ↦ Finset.mem_univ _) (sparsityConstant (lmax := lmax) B η)
    (fun σ _ ↦ card_farField_fiber_le B η σ)
    (fun σ ↦ ((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card)

/-- Symmetry identity equating target and source cluster-size sums over `farFieldBlocks`. -/
theorem sum_farField_clusterSize_snd_eq_fst {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) :
    ∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card =
      ∑ b ∈ farFieldBlocks (lmax := lmax) B η,
        ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card :=
  Finset.sum_bij (fun b _ ↦ b.swap) (fun _ hb ↦ mem_farFieldBlocks_swap.mpr hb)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun b hb ↦ ⟨b.swap, mem_farFieldBlocks_swap.mpr hb, b.swap_swap⟩) (fun _ _ ↦ rfl)

/-- Base-$2^d$ far-field source occupancy bound
$\sum_{\sigma \times \tau \in A_{\mathcal{T}_{I \times I}}} n_\sigma \le
C_{\mathrm{sp}} n (\log_{2^d}(n) + 1)$ (`\label{lem:bc_estimates}`, `main_draft.tex`,
line 1920). -/
theorem sum_farField_clusterSize_fst_le_logb_two_pow {d lmax n : ℕ} (hd : 1 ≤ d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (hleaf : 1 ≤ leafBound n d lmax) :
    (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ)) ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n * (Real.logb ((2 : ℝ) ^ d) n + 1) := by
  have h1 : (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ)) ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * ∑ σ : ClusterTree.DyadicNode d lmax,
        (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) := by
    exact_mod_cast sum_farField_clusterSize_fst_le_mul_sum X B η
  exact (h1.trans (mul_le_mul_of_nonneg_left (sum_clusterSize_le_logb_two_pow hd X B hX hleaf)
    (Nat.cast_nonneg _))).trans_eq (by ring)

/-- Base-$2$ far-field source occupancy bound
$\sum_{\sigma \times \tau \in A_{\mathcal{T}_{I \times I}}} n_\sigma \le
C_{\mathrm{sp}} n (\log_2(n) + 1)$ (`\label{eqn:estimates:b}` in `\label{lem:bc_estimates}`,
`main_draft.tex`, lines 1892–1893). -/
theorem sum_farField_clusterSize_fst_le {d lmax n : ℕ} (hd : 1 ≤ d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (hleaf : 1 ≤ leafBound n d lmax) :
    (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ)) ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n * (Real.logb 2 n + 1) := by
  have h1 : (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ)) ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * ∑ σ : ClusterTree.DyadicNode d lmax,
        (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) := by
    exact_mod_cast sum_farField_clusterSize_fst_le_mul_sum X B η
  exact (h1.trans (mul_le_mul_of_nonneg_left (sum_clusterSize_le_logb_two hd X B hX hleaf)
    (Nat.cast_nonneg _))).trans_eq (by ring)

/-- Base-$2^d$ far-field target occupancy bound
$\sum_{\sigma \times \tau \in A_{\mathcal{T}_{I \times I}}} n_\tau \le
C_{\mathrm{sp}} n (\log_{2^d}(n) + 1)$. -/
theorem sum_farField_clusterSize_snd_le_logb_two_pow {d lmax n : ℕ} (hd : 1 ≤ d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (hleaf : 1 ≤ leafBound n d lmax) :
    (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n * (Real.logb ((2 : ℝ) ^ d) n + 1) := by
  have heq : (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) =
      ∑ b ∈ farFieldBlocks (lmax := lmax) B η,
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) := by
    exact_mod_cast sum_farField_clusterSize_snd_eq_fst X B η
  rw [heq]; exact sum_farField_clusterSize_fst_le_logb_two_pow hd X B η hX hleaf

/-- Base-$2$ far-field target occupancy bound
$\sum_{\sigma \times \tau \in A_{\mathcal{T}_{I \times I}}} n_\tau \le
C_{\mathrm{sp}} n (\log_2(n) + 1)$. -/
theorem sum_farField_clusterSize_snd_le {d lmax n : ℕ} (hd : 1 ≤ d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (hleaf : 1 ≤ leafBound n d lmax) :
    (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n * (Real.logb 2 n + 1) := by
  have heq : (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) =
      ∑ b ∈ farFieldBlocks (lmax := lmax) B η,
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) := by
    exact_mod_cast sum_farField_clusterSize_snd_eq_fst X B η
  rw [heq]; exact sum_farField_clusterSize_fst_le hd X B η hX hleaf

/-- Near-field block count estimate
$\sum_{\sigma \times \tau \in D_{\mathcal{T}_{I \times I}}} 1 \le C_{\mathrm{sp}} n /
C_{\mathrm{leaf}}$ (`\label{eqn:estimates:d}` in `\label{lem:bc_estimates}`, `main_draft.tex`,
lines 1894–1895). -/
theorem card_nearFieldBlocks_le {n d lmax : ℕ} (hn : 1 ≤ n) (B : ClusterTree.Box d) (η : ℝ) :
    ((nearFieldBlocks (lmax := lmax) B η).card : ℝ) ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n / leafBound n d lmax := by
  let X₀ : Fin 0 → EuclideanSpace ℝ (Fin d) := fun i ↦ Fin.elim0 i
  have hle := sum_fst_le_mul_sum (nearFieldBlocks (lmax := lmax) B η)
    (ClusterTree.bisectClusterTree lmax X₀ B).leaves
    (fun _ hb ↦ (nearFieldBlocks_subset_leaves hb).1) (sparsityConstant (lmax := lmax) B η)
    (fun σ _ ↦ card_nearField_fiber_le B η σ) (fun _ ↦ 1)
  have hnat : (nearFieldBlocks (lmax := lmax) B η).card ≤
      sparsityConstant (lmax := lmax) B η * 2 ^ (d * lmax) := by
    simpa [ClusterTree.card_leaves_bisectClusterTree, pow_mul] using hle
  rw [mul_div_assoc, div_leafBound_eq hn d lmax]
  exact_mod_cast hnat

/-! ### 4. Translation-Invariant Far-Field Coupling Count (`ssec:translation_invariance`) -/

/-- Relative integer grid offset $\mathrm{gridCoord}(\sigma) - \mathrm{gridCoord}(\tau) \in
\mathbb{Z}^d$ of a dyadic block pair $b = (\sigma, \tau)$. -/
def gridOffset {d lmax : ℕ}
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) (k : Fin d) : ℤ :=
  (ClusterTree.gridCoord b.1.path k : ℤ) - (ClusterTree.gridCoord b.2.path k : ℤ)

/-- Definitional expansion of `gridOffset`. -/
theorem gridOffset_def {d lmax : ℕ}
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    gridOffset b = fun k ↦
      (ClusterTree.gridCoord b.1.path k : ℤ) - (ClusterTree.gridCoord b.2.path k : ℤ) := by rfl

/-- Coordinatewise evaluation of `gridOffset`. -/
@[simp, grind =]
theorem gridOffset_apply {d lmax : ℕ}
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) (k : Fin d) :
    gridOffset b k =
      (ClusterTree.gridCoord b.1.path k : ℤ) - (ClusterTree.gridCoord b.2.path k : ℤ) := by rfl

/-- Affine shift equivariance of univariate Chebyshev nodes on $[a + c, b + c]$. -/
theorem chebNode1D_add_right (a b c : ℝ) (p : ℕ) (hp : 0 < p) (j : Fin p) :
    chebNode1D (a + c) (b + c) p hp j = chebNode1D a b p hp j + c := by
  rw [chebNode1D_def, chebNode1D_def, Polynomial.Chebyshev.affineChebyshevZeroNode_def,
    Polynomial.Chebyshev.affineChebyshevZeroNode_def]; ring

private lemma boxChebNode_boxOf_cube_apply {d lmax : ℕ} {α β : ℝ} (hle : α ≤ β)
    (σ : ClusterTree.DyadicNode d lmax) (pₛ : ℕ) (hpₛ : 0 < pₛ) (i : Fin d → Fin pₛ)
    (k : Fin d) :
    boxChebNode (σ.boxOf (ClusterTree.Box.cube α β hle d)) pₛ hpₛ i k =
      chebNode1D α (α + (β - α) / 2 ^ σ.level) pₛ hpₛ (i k) +
        (ClusterTree.gridCoord σ.path k : ℝ) * ((β - α) / 2 ^ σ.level) := by
  rw [boxChebNode_apply, ClusterTree.DyadicNode.boxOf_def,
    ClusterTree.Box.iterBisect_cube_lo, ClusterTree.Box.iterBisect_cube_hi]
  have hhi : α + ((ClusterTree.gridCoord σ.path k : ℝ) + 1) * ((β - α) / 2 ^ σ.level) =
      (α + (β - α) / 2 ^ σ.level) +
        (ClusterTree.gridCoord σ.path k : ℝ) * ((β - α) / 2 ^ σ.level) := by ring
  rw [hhi, chebNode1D_add_right]

/-- Translation-invariant far-field coupling identity (`\label{ssec:translation_invariance}`,
`main_draft.tex`, lines 937–944): on a uniform hypercube `ClusterTree.Box.cube α β hle d`, any
two equal-level block pairs `b₁` and `b₂` at the same tree depth with identical `gridOffset`
induce identical PTTK coefficient tensors $\boldsymbol{\mathcal{M}}_{b_1} =
\boldsymbol{\mathcal{M}}_{b_2}$. -/
theorem pttkTensor_eq_of_gridOffset_eq {d dθ lmax : ℕ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ}
    (hκ : IsTranslationInvariantKernel κ) {α β : ℝ} (hle : α ≤ β)
    (Bθ : ClusterTree.Box dθ) (pₛ pθ : ℕ) (hpₛ : 0 < pₛ) (hpθ : 0 < pθ)
    {b₁ b₂ : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb₁ : b₁.1.level = b₁.2.level) (hb₂ : b₂.1.level = b₂.2.level)
    (hl : b₁.1.level = b₂.1.level) (hoff : gridOffset b₁ = gridOffset b₂) :
    pttkTensor κ (b₁.1.boxOf (ClusterTree.Box.cube α β hle d))
        (b₁.2.boxOf (ClusterTree.Box.cube α β hle d)) Bθ pₛ pθ hpₛ hpθ =
      pttkTensor κ (b₂.1.boxOf (ClusterTree.Box.cube α β hle d))
        (b₂.2.boxOf (ClusterTree.Box.cube α β hle d)) Bθ pₛ pθ hpₛ hpθ := by
  let B := ClusterTree.Box.cube α β hle d
  rw [isTranslationInvariantKernel_def] at hκ; funext idx; rw [pttkTensor_def, pttkTensor_def]
  set x₁ := boxChebNode (b₁.1.boxOf B) pₛ hpₛ (pttkLeftCoord idx)
  set y₁ := boxChebNode (b₁.2.boxOf B) pₛ hpₛ (pttkRightCoord idx)
  set x₂ := boxChebNode (b₂.1.boxOf B) pₛ hpₛ (pttkLeftCoord idx)
  set y₂ := boxChebNode (b₂.2.boxOf B) pₛ hpₛ (pttkRightCoord idx)
  have hy : y₁ = y₂ + (x₁ - x₂) := by
    ext k
    simp only [PiLp.add_apply, PiLp.sub_apply, x₁, y₁, x₂, y₂, B,
      boxChebNode_boxOf_cube_apply hle]
    have hpow₁₂ : (2 : ℝ) ^ b₁.2.level = (2 : ℝ) ^ b₁.1.level := by rw [hb₁]
    have hpow₂₁ : (2 : ℝ) ^ b₂.1.level = (2 : ℝ) ^ b₁.1.level := by rw [hl]
    have hpow₂₂ : (2 : ℝ) ^ b₂.2.level = (2 : ℝ) ^ b₁.1.level := by rw [← hb₂, hl]
    rw [hpow₁₂, hpow₂₁, hpow₂₂]
    have hk_int := congrArg (Int.cast (R := ℝ)) (congrFun hoff k)
    simp only [gridOffset_apply, Int.cast_sub, Int.cast_natCast] at hk_int
    have hk_sub : (ClusterTree.gridCoord b₁.1.path k : ℝ) -
        (ClusterTree.gridCoord b₂.1.path k : ℝ) =
        (ClusterTree.gridCoord b₁.2.path k : ℝ) -
          (ClusterTree.gridCoord b₂.2.path k : ℝ) := by linarith
    calc chebNode1D α (α + (β - α) / 2 ^ b₁.1.level) pₛ hpₛ (pttkRightCoord idx k) +
          (ClusterTree.gridCoord b₁.2.path k : ℝ) * ((β - α) / 2 ^ b₁.1.level)
        = chebNode1D α (α + (β - α) / 2 ^ b₁.1.level) pₛ hpₛ (pttkRightCoord idx k) +
            ((ClusterTree.gridCoord b₂.2.path k : ℝ) +
              ((ClusterTree.gridCoord b₁.2.path k : ℝ) -
                (ClusterTree.gridCoord b₂.2.path k : ℝ))) * ((β - α) / 2 ^ b₁.1.level) := by ring
      _ = _ := by rw [← hk_sub]; ring
  rw [(add_sub_cancel x₂ x₁).symm, hy, hκ]

/-- Number $M_A$ of unique level-and-offset classes `(b.1.level, gridOffset b)` across far-field
blocks $b \in A_{\mathcal{T}_{I \times I}}$ (`\label{ssec:translation_invariance}`,
`main_draft.tex`, line 943). -/
noncomputable def uniqueFarFieldCouplingCount {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) : ℕ :=
  ((farFieldBlocks (lmax := lmax) B η).image (fun b ↦ (b.1.level, gridOffset b))).card

/-- Definitional expansion of `uniqueFarFieldCouplingCount`. -/
theorem uniqueFarFieldCouplingCount_def {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    uniqueFarFieldCouplingCount (lmax := lmax) B η =
      ((farFieldBlocks (lmax := lmax) B η).image (fun b ↦ (b.1.level, gridOffset b))).card := by
  rfl

/-- Under translation invariance on a uniform hypercube, all far-field PTTK coupling tensors
$\{\boldsymbol{\mathcal{M}}_b : b \in A_{\mathcal{T}_{I \times I}}\}$ are covered by a finite
family of cardinality at most `uniqueFarFieldCouplingCount`. -/
theorem exists_finset_pttkTensor_card_le {d dθ lmax : ℕ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ}
    (hκ : IsTranslationInvariantKernel κ) {α β : ℝ} (hle : α ≤ β) (η : ℝ)
    (Bθ : ClusterTree.Box dθ) (pₛ pθ : ℕ) (hpₛ : 0 < pₛ) (hpθ : 0 < pθ) :
    let B := ClusterTree.Box.cube α β hle d
    ∃ S : Finset (((m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) → ℝ),
      S.card ≤ uniqueFarFieldCouplingCount (lmax := lmax) B η ∧
        ∀ b ∈ farFieldBlocks (lmax := lmax) B η,
          pttkTensor κ (b.1.boxOf B) (b.2.boxOf B) Bθ pₛ pθ hpₛ hpθ ∈ S := by
  classical
  intro B
  let keys := (farFieldBlocks (lmax := lmax) B η).image (fun b ↦ (b.1.level, gridOffset b))
  let S := (farFieldBlocks (lmax := lmax) B η).image
    (fun b ↦ pttkTensor κ (b.1.boxOf B) (b.2.boxOf B) Bθ pₛ pθ hpₛ hpθ)
  refine ⟨S, ?_, fun b hb ↦ Finset.mem_image_of_mem _ hb⟩
  rw [uniqueFarFieldCouplingCount_def]
  have hsurj : ∀ T ∈ S, ∃ k ∈ keys, ∃ b ∈ farFieldBlocks (lmax := lmax) B η,
      (b.1.level, gridOffset b) = k ∧
        pttkTensor κ (b.1.boxOf B) (b.2.boxOf B) Bθ pₛ pθ hpₛ hpθ = T := fun T hT ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨(b.1.level, gridOffset b), Finset.mem_image_of_mem _ hb, b, hb, rfl, rfl⟩
  choose fk hfk_mem bf hbf hbf_key hbf_eq using hsurj
  refine Finset.card_le_card_of_injOn (fun T ↦ if hT : T ∈ S then fk T hT else (0, fun _ ↦ 0))
    (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
  · rw [Finset.mem_coe] at hT ⊢; simp only [hT, ↓reduceDIte]; exact hfk_mem T hT
  · rw [Finset.mem_coe] at hT₁ hT₂; simp only [hT₁, hT₂, ↓reduceDIte] at heq
    have hkey := Prod.mk.inj ((hbf_key T₁ hT₁).trans (heq.trans (hbf_key T₂ hT₂).symm))
    rw [← hbf_eq T₁ hT₁, ← hbf_eq T₂ hT₂]
    exact pttkTensor_eq_of_gridOffset_eq hκ hle Bθ pₛ pθ hpₛ hpθ
      (level_eq_of_mem_farFieldBlocks (hbf T₁ hT₁))
      (level_eq_of_mem_farFieldBlocks (hbf T₂ hT₂)) hkey.1 hkey.2

private lemma ancestor_gridCoord_sub_mem_Icc {d lmax l : ℕ} (hd : 1 ≤ d)
    {α β : ℝ} (hle : α ≤ β) {pσ pτ : ClusterTree.DyadicNode d lmax}
    (hpσ : pσ.level = l) (hpτ : pτ.level = l)
    (hna : ¬ ClusterTree.Box.IsAdmissible (Real.sqrt d)
      (pσ.boxOf (ClusterTree.Box.cube α β hle d)) (pτ.boxOf (ClusterTree.Box.cube α β hle d)))
    (k : Fin d) :
    (ClusterTree.gridCoord pσ.path k : ℤ) - (ClusterTree.gridCoord pτ.path k : ℤ) ∈
      Finset.Icc (-1 : ℤ) 1 := by
  let B := ClusterTree.Box.cube α β hle d
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [ClusterTree.Box.isAdmissible_iff, not_le] at hna
  rw [ClusterTree.DyadicNode.diam_boxOf, ClusterTree.DyadicNode.diam_boxOf,
    ClusterTree.Box.diam_cube, hpσ, hpτ, max_self, mul_div_assoc] at hna
  set hl : ℝ := (β - α) / 2 ^ l
  have hdist_lt : (pσ.boxOf B).dist (pτ.boxOf B) < hl := lt_of_mul_lt_mul_left hna hsqrt_pos.le
  have hl_pos : 0 < hl := (ClusterTree.Box.dist_nonneg _ _).trans_lt hdist_lt
  rw [ClusterTree.Box.dist_def] at hdist_lt
  have hterm_lt : (max 0 ((pσ.boxOf B).lo k - (pτ.boxOf B).hi k)) ^ 2 +
      (max 0 ((pτ.boxOf B).lo k - (pσ.boxOf B).hi k)) ^ 2 < hl ^ 2 :=
    lt_of_le_of_lt (Finset.single_le_sum
      (f := fun i ↦ (max 0 ((pσ.boxOf B).lo i - (pτ.boxOf B).hi i)) ^ 2 +
        (max 0 ((pτ.boxOf B).lo i - (pσ.boxOf B).hi i)) ^ 2)
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k))
      ((Real.sqrt_lt' hl_pos).mp hdist_lt)
  have hdiff1 : (pσ.boxOf B).lo k - (pτ.boxOf B).hi k < hl :=
    lt_of_le_of_lt (le_max_right _ _) (by
      nlinarith [sq_nonneg (max 0 ((pτ.boxOf B).lo k - (pσ.boxOf B).hi k)),
        le_max_left (0 : ℝ) ((pσ.boxOf B).lo k - (pτ.boxOf B).hi k)])
  have hdiff2 : (pτ.boxOf B).lo k - (pσ.boxOf B).hi k < hl :=
    lt_of_le_of_lt (le_max_right _ _) (by
      nlinarith [sq_nonneg (max 0 ((pσ.boxOf B).lo k - (pτ.boxOf B).hi k)),
        le_max_left (0 : ℝ) ((pτ.boxOf B).lo k - (pσ.boxOf B).hi k)])
  have h2σ : (2 : ℝ) ^ pσ.level = (2 : ℝ) ^ l := by rw [hpσ]
  have h2τ : (2 : ℝ) ^ pτ.level = (2 : ℝ) ^ l := by rw [hpτ]
  rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.DyadicNode.boxOf_def,
    ClusterTree.Box.iterBisect_cube_lo, ClusterTree.Box.iterBisect_cube_hi, h2σ, h2τ]
    at hdiff1 hdiff2
  have hr1 : ((ClusterTree.gridCoord pσ.path k : ℤ) : ℝ) <
      (((ClusterTree.gridCoord pτ.path k : ℤ) + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [lt_of_mul_lt_mul_right (a := hl)
      (by linarith : ((ClusterTree.gridCoord pσ.path k : ℝ) -
        ((ClusterTree.gridCoord pτ.path k : ℝ) + 1)) * hl < 1 * hl) hl_pos.le]
  have hr2 : ((ClusterTree.gridCoord pτ.path k : ℤ) : ℝ) <
      (((ClusterTree.gridCoord pσ.path k : ℤ) + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [lt_of_mul_lt_mul_right (a := hl)
      (by linarith : ((ClusterTree.gridCoord pτ.path k : ℝ) -
        ((ClusterTree.gridCoord pσ.path k : ℝ) + 1)) * hl < 1 * hl) hl_pos.le]
  have hi1 := Int.cast_lt.mp hr1; have hi2 := Int.cast_lt.mp hr2
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma exists_gridCoord_ancestor_mul_two_add {d lmax l : ℕ}
    (σ : ClusterTree.DyadicNode d lmax) (hσ : σ.level = l + 1) :
    ∃ c : Fin d → Fin 2, ∀ k : Fin d,
      ClusterTree.gridCoord σ.path k =
        2 * ClusterTree.gridCoord (σ.ancestor l (by omega)).path k + (c k).1 := by
  rcases σ with ⟨lev, hle, path⟩; dsimp only at hσ; subst hσ
  refine ⟨path (Fin.last l), fun k ↦ ?_⟩
  conv_lhs => rw [← Fin.snoc_init_self path]
  rw [ClusterTree.gridCoord_snoc]; rfl

private lemma gridCoord_eq_zero_of_level_zero {d lmax : ℕ}
    (σ : ClusterTree.DyadicNode d lmax) (hσ : σ.level = 0) (k : Fin d) :
    ClusterTree.gridCoord σ.path k = 0 := by
  rcases σ with ⟨l, hle, p⟩; dsimp only at hσ; subst hσ
  exact ClusterTree.gridCoord_zero p k

/-- Uniform-cube translation-invariance bound (`\label{ssec:translation_invariance}`,
`main_draft.tex`, lines 943–944): for `1 ≤ d` and `η = Real.sqrt d`, the number of unique
far-field level-and-offset classes satisfies $M_A \le 7^d (l_{\max} + 1)$. -/
theorem uniqueFarFieldCouplingCount_le {d lmax : ℕ} (hd : 1 ≤ d) (α β : ℝ) (hle : α ≤ β) :
    uniqueFarFieldCouplingCount (lmax := lmax)
      (ClusterTree.Box.cube α β hle d) (Real.sqrt d) ≤ 7 ^ d * (lmax + 1) := by
  let B := ClusterTree.Box.cube α β hle d
  let box7 : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-3 : ℤ) 3
  have hsub : (farFieldBlocks (lmax := lmax) B (Real.sqrt d)).image
      (fun b ↦ (b.1.level, gridOffset b)) ⊆ Finset.range (lmax + 1) ×ˢ box7 := by
    intro p hp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    have hb_node : b ∈ blockTreeNodes B (Real.sqrt d) := (mem_farFieldBlocks_iff.mp hb).1
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le b.1.le_lmax), ?_⟩
    dsimp only; rw [Fintype.mem_piFinset]; intro k
    cases hlev : b.1.level with
    | zero =>
        have hlev2 : b.2.level = 0 := (level_eq_of_mem_blockTreeNodes hb_node).symm.trans hlev
        rw [gridOffset_apply, gridCoord_eq_zero_of_level_zero b.1 hlev k,
          gridCoord_eq_zero_of_level_zero b.2 hlev2 k]
        decide
    | succ l =>
        have hlev2 : b.2.level = l + 1 := (level_eq_of_mem_blockTreeNodes hb_node).symm.trans hlev
        let p₁ := b.1.ancestor l (by omega); let p₂ := b.2.ancestor l (by omega)
        have hp_mem := Finset.mem_Icc.mp (ancestor_gridCoord_sub_mem_Icc hd hle
          (pσ := p₁) (pτ := p₂) rfl rfl
          ((mem_blockTreeNodes_iff.mp hb_node).not_admissible_ancestor (by omega) (by omega)) k)
        obtain ⟨c₁, hc₁⟩ := exists_gridCoord_ancestor_mul_two_add b.1 hlev
        obtain ⟨c₂, hc₂⟩ := exists_gridCoord_ancestor_mul_two_add b.2 hlev2
        have hc₁_lt : (c₁ k).1 < 2 := (c₁ k).2; have hc₂_lt : (c₂ k).1 < 2 := (c₂ k).2
        rw [gridOffset_apply, hc₁ k, hc₂ k, Finset.mem_Icc]
        change -3 ≤ ((2 * ClusterTree.gridCoord p₁.path k + (c₁ k).1 : ℕ) : ℤ) -
            ((2 * ClusterTree.gridCoord p₂.path k + (c₂ k).1 : ℕ) : ℤ) ∧
          ((2 * ClusterTree.gridCoord p₁.path k + (c₁ k).1 : ℕ) : ℤ) -
            ((2 * ClusterTree.gridCoord p₂.path k + (c₂ k).1 : ℕ) : ℤ) ≤ 3
        omega
  rw [uniqueFarFieldCouplingCount_def]
  refine (Finset.card_le_card hsub).trans_eq ?_
  have hcard7 : (Finset.Icc (-3 : ℤ) 3).card = 7 := by decide
  simp [box7, Finset.card_product, Fintype.card_piFinset, hcard7, Nat.mul_comm]

/-- Specialization of `uniqueFarFieldCouplingCount_le` to `defaultEta d`. -/
theorem uniqueFarFieldCouplingCount_le_defaultEta {d lmax : ℕ} (hd : 1 ≤ d)
    (α β : ℝ) (hle : α ≤ β) :
    uniqueFarFieldCouplingCount (lmax := lmax)
      (ClusterTree.Box.cube α β hle d) (defaultEta d) ≤ 7 ^ d * (lmax + 1) := by
  rw [defaultEta_def]; exact uniqueFarFieldCouplingCount_le hd α β hle

/-- Base-$2^d$ logarithmic bound $M_A \le 7^d (\log_{2^d}(n) + 1)$ on a uniform hypercube when
$1 \le d$ and $1 \le C_{\mathrm{leaf}}$. -/
theorem uniqueFarFieldCouplingCount_le_logb_two_pow {n d lmax : ℕ} (hd : 1 ≤ d)
    (α β : ℝ) (hle : α ≤ β) (hleaf : 1 ≤ leafBound n d lmax) :
    (uniqueFarFieldCouplingCount (lmax := lmax)
      (ClusterTree.Box.cube α β hle d) (Real.sqrt d) : ℝ) ≤
      (7 : ℝ) ^ d * (Real.logb ((2 : ℝ) ^ d) n + 1) := by
  have h1 : (uniqueFarFieldCouplingCount (lmax := lmax)
      (ClusterTree.Box.cube α β hle d) (Real.sqrt d) : ℝ) ≤ (7 : ℝ) ^ d * ((lmax : ℝ) + 1) := by
    exact_mod_cast uniqueFarFieldCouplingCount_le (lmax := lmax) hd α β hle
  refine h1.trans ?_; gcongr; exact level_le_logb_two_pow_of_one_le_leafBound hd hleaf

/-- Base-$2$ logarithmic bound $M_A \le 7^d (\log_2(n) + 1)$ on a uniform hypercube when
$1 \le d$ and $1 \le C_{\mathrm{leaf}}$ (`main_draft.tex`, line 943). -/
theorem uniqueFarFieldCouplingCount_le_logb_two {n d lmax : ℕ} (hd : 1 ≤ d)
    (α β : ℝ) (hle : α ≤ β) (hleaf : 1 ≤ leafBound n d lmax) :
    (uniqueFarFieldCouplingCount (lmax := lmax)
      (ClusterTree.Box.cube α β hle d) (Real.sqrt d) : ℝ) ≤
      (7 : ℝ) ^ d * (Real.logb 2 n + 1) := by
  have h1 : (uniqueFarFieldCouplingCount (lmax := lmax)
      (ClusterTree.Box.cube α β hle d) (Real.sqrt d) : ℝ) ≤ (7 : ℝ) ^ d * ((lmax : ℝ) + 1) := by
    exact_mod_cast uniqueFarFieldCouplingCount_le (lmax := lmax) hd α β hle
  refine h1.trans ?_; gcongr; exact level_le_logb_two_of_one_le_leafBound hd hleaf

end Papers.arxiv_2511_03109
