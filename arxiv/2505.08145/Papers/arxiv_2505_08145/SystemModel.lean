module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2505_08145.Hierarchy

/-!
# Federated Empirical Risk Minimization and Benchmark Architectures

This module formalizes the distributed empirical risk minimization objective, recursive multi-layer
aggregated losses, dataset-size-weighted loss formulation, and concrete benchmark hierarchies for
`arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.localEmpiricalLoss`, `Hierarchy.globalLoss`,
  `Hierarchy.aggregatedLoss`, `Hierarchy.IsGlobalMinimizer`: local sample average loss, global
  device-averaged objective, recursive multi-layer aggregated losses, and equivalence between
  hierarchical cloud aggregation and global loss.
* `Papers.arxiv_2505_08145.Hierarchy.subtreeSamples`, `Hierarchy.weightedGlobalLoss`,
  `Hierarchy.weightedAggregatedLoss`: dataset-size-weighted hierarchical loss formulation and its
  reduction to uniform device weighting under equal dataset sizes.
* `Papers.arxiv_2505_08145.fig1Hierarchy`, `uniformBranchingHierarchy`, `exp6LayerHierarchy`,
  `exp4LayerHierarchy`, `exp3LayerHierarchy`, `exp2LayerHierarchy`, `exp1LayerHierarchy`:
  instantiated 3-layer illustrative network and 96-device experimental architectures.

## Source correspondence

* Section II.A (`Multi-Layer Setup`, Figure 1): `fig1Hierarchy`, `fig1Hierarchy_totalDevices`,
  `fig1Hierarchy_layerCard_one`, `fig1Hierarchy_layerCard_two`, `fig1Hierarchy_layerCard_three`,
  `fig1Hierarchy_layer1_deviceCounts`, `fig1Hierarchy_layer2_deviceCounts`.
* Section II.B (`Learning Problem`): `localEmpiricalLoss`, `Hierarchy.globalLoss`,
  `Hierarchy.aggregatedLoss`,
  `Hierarchy.aggregatedLoss_eq_subtree_avg`, `Hierarchy.aggregatedLoss_cloud_eq_globalLoss`,
  `Hierarchy.topLayer_weighted_sum_aggregatedLoss_eq_globalLoss`, `Hierarchy.IsGlobalMinimizer`.
* Section III.A Remark 1 (dataset-size-weighted formulation): `Hierarchy.subtreeSamples`,
  `Hierarchy.weightedGlobalLoss`, `Hierarchy.weightedAggregatedLoss`,
  `Hierarchy.weightedAggregatedLoss_eq_subtree_weighted_avg`,
  `Hierarchy.weightedAggregatedLoss_cloud_eq_weightedGlobalLoss`,
  `Hierarchy.weightedAggregatedLoss_const_eq_aggregatedLoss`.
* Section VI.A (`Data Distribution and Hierarchical Setups`): `uniformBranchingHierarchy`,
  `exp6LayerHierarchy`, `exp4LayerHierarchy`, `exp3LayerHierarchy`, `exp2LayerHierarchy`,
  `exp1LayerHierarchy`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_08145

/-! ### Distributed Empirical Risk Minimization & Hierarchical Loss Equivalence -/

section LearningProblem

variable {N d : ℕ}

/-- Empirical local loss at a device over a finite local dataset `D_loc`, averaging sample-wise
loss values `ℓ s w` at model parameter vector `w ∈ ℝ^d`. -/
@[expose]
noncomputable def localEmpiricalLoss {Sample : Type*}
    (ℓ : Sample → EuclideanSpace ℝ (Fin d) → ℝ)
    (D_loc : Finset Sample) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (D_loc.card : ℝ)⁻¹ * ∑ s ∈ D_loc, ℓ s w

theorem localEmpiricalLoss_def {Sample : Type*}
    (ℓ : Sample → EuclideanSpace ℝ (Fin d) → ℝ)
    (D_loc : Finset Sample) (w : EuclideanSpace ℝ (Fin d)) :
    localEmpiricalLoss ℓ D_loc w = (D_loc.card : ℝ)⁻¹ * ∑ s ∈ D_loc, ℓ s w :=
  rfl

/-- On a nonempty dataset where every sample incurs loss `c`, `localEmpiricalLoss` equals `c`. -/
theorem localEmpiricalLoss_const {Sample : Type*} (D_loc : Finset Sample)
    (hD : D_loc.Nonempty) (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    localEmpiricalLoss (fun _ _ ↦ c) D_loc w = c := by
  have hne : (D_loc.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_pos.ne'
  simp [localEmpiricalLoss, nsmul_eq_mul, inv_mul_cancel_left₀ hne]

namespace Hierarchy

/-- Global empirical loss $F(\mathbf{w}) = \frac{1}{N_{\mathrm{tot}}} \sum_i F_i(\mathbf{w})$
across all devices in `H`. -/
@[expose]
noncomputable def globalLoss (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (H.totalDevices : ℝ)⁻¹ * ∑ i : H.Node 0, F_loc i w

theorem globalLoss_def (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    H.globalLoss F_loc w = (H.totalDevices : ℝ)⁻¹ * ∑ i : H.Node 0, F_loc i w :=
  rfl

/-- Recursive multi-layer aggregated loss $F_u(\mathbf{w})$ at node `u` in layer `n`: equals the
device local loss `F_loc i w` at layer `0`, and weights connected child losses by
`deviceCount v / deviceCount u` at layer `n + 1`. -/
noncomputable def aggregatedLoss (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    {n : Fin (N + 1)} (u : H.Node n) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Fin.induction
    (motive := fun k ↦ H.Node k → ℝ)
    (fun i ↦ F_loc i w)
    (fun k prev u' ↦
      ∑ v ∈ H.children k u', ((H.deviceCount v : ℝ) / (H.deviceCount u' : ℝ)) * prev v)
    n u

@[simp, grind =]
theorem aggregatedLoss_zero (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : H.Node 0) (w : EuclideanSpace ℝ (Fin d)) :
    H.aggregatedLoss F_loc i w = F_loc i w :=
  (by simp [aggregatedLoss] : H.aggregatedLoss F_loc i w = F_loc i w)

@[simp, grind =]
theorem aggregatedLoss_succ (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin N) (u : H.Node k.succ) (w : EuclideanSpace ℝ (Fin d)) :
    H.aggregatedLoss F_loc u w =
      ∑ v ∈ H.children k u,
        ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) * H.aggregatedLoss F_loc v w :=
  (by simp [aggregatedLoss] :
    H.aggregatedLoss F_loc u w =
      ∑ v ∈ H.children k u,
        ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) * H.aggregatedLoss F_loc v w)

/-- At every layer `n`, the recursively aggregated loss at node `u` equals the uniform average of
device losses across `H.subtreeDevices u`. -/
theorem aggregatedLoss_eq_subtree_avg (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    {n : Fin (N + 1)} (u : H.Node n) (w : EuclideanSpace ℝ (Fin d)) :
    H.aggregatedLoss F_loc u w =
      (H.deviceCount u : ℝ)⁻¹ * ∑ i ∈ H.subtreeDevices u, F_loc i w := by
  induction n using Fin.induction with
  | zero =>
    simp
  | succ k ih =>
    rw [H.aggregatedLoss_succ, H.subtreeDevices_succ_eq_biUnion k u, Finset.sum_biUnion,
      Finset.mul_sum]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [ih v]
      have hv : (H.deviceCount v : ℝ) ≠ 0 := H.cast_deviceCount_ne_zero v
      calc
        ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) *
            ((H.deviceCount v : ℝ)⁻¹ * ∑ i ∈ H.subtreeDevices v, F_loc i w)
          = ((H.deviceCount v : ℝ) * (H.deviceCount v : ℝ)⁻¹) *
              ((H.deviceCount u : ℝ)⁻¹ * ∑ i ∈ H.subtreeDevices v, F_loc i w) := by
            ring
        _ = (H.deviceCount u : ℝ)⁻¹ * ∑ i ∈ H.subtreeDevices v, F_loc i w := by
            rw [mul_inv_cancel₀ hv, one_mul]
    · intro v₁ _ v₂ _ hne
      exact H.disjoint_subtreeDevices hne

/-- At layer `1` (for `0 < N`), the aggregated loss at edge server `u` equals the uniform average
of `F_loc i w` over its connected child devices `H.children ⟨0, hN⟩ u`. -/
theorem aggregatedLoss_layer_one (H : Hierarchy N) (hN : 0 < N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : H.Node (⟨0, hN⟩ : Fin N).succ) (w : EuclideanSpace ℝ (Fin d)) :
    H.aggregatedLoss F_loc u w =
      (H.deviceCount u : ℝ)⁻¹ * ∑ i ∈ H.children ⟨0, hN⟩ u, F_loc i w := by
  rw [H.aggregatedLoss_eq_subtree_avg, H.subtreeDevices_one_eq_children hN]
  rfl

/-- Hierarchical cloud aggregation reproduces the global loss $F(\mathbf{w})$ exactly. -/
theorem aggregatedLoss_cloud_eq_globalLoss (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    H.aggregatedLoss F_loc H.cloud w = H.globalLoss F_loc w := by
  rw [H.aggregatedLoss_eq_subtree_avg, H.deviceCount_cloud, H.subtreeDevices_cloud, globalLoss_def]

/-- Across any layer `n`, weighting each node's aggregated loss by `H.deviceCount u / N_tot` sums
to `H.globalLoss F_loc w`. -/
theorem layer_weighted_sum_aggregatedLoss_eq_globalLoss (H : Hierarchy N)
    (n : Fin (N + 1)) (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    (H.totalDevices : ℝ)⁻¹ *
      ∑ u : H.Node n, (H.deviceCount u : ℝ) * H.aggregatedLoss F_loc u w =
      H.globalLoss F_loc w := by
  rw [globalLoss_def, H.sum_devices_eq_sum_subtreeDevices n]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [H.aggregatedLoss_eq_subtree_avg, ← mul_assoc,
    mul_inv_cancel₀ (H.cast_deviceCount_ne_zero u), one_mul]

/-- Top-edge-layer hierarchical loss decomposition (`0 < N`): weighting layer-`(N - 1)` server
losses by `H.deviceCount u / N_tot` recovers `H.globalLoss F_loc w`. -/
theorem topLayer_weighted_sum_aggregatedLoss_eq_globalLoss (H : Hierarchy N) (hN : 0 < N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    (H.totalDevices : ℝ)⁻¹ *
      ∑ u : H.Node ⟨N - 1, by omega⟩, (H.deviceCount u : ℝ) * H.aggregatedLoss F_loc u w =
      H.globalLoss F_loc w :=
  H.layer_weighted_sum_aggregatedLoss_eq_globalLoss ⟨N - 1, by omega⟩ F_loc w

/-- Global optimality predicate $\mathbf{w}^* \in \arg\min_{\mathbf{w} \in \mathbb{R}^d}
F(\mathbf{w})$ for the federated learning objective. -/
@[expose]
def IsGlobalMinimizer (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMinOn (H.globalLoss F_loc) Set.univ wStar

theorem isGlobalMinimizer_def (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) :
    H.IsGlobalMinimizer F_loc wStar = IsMinOn (H.globalLoss F_loc) Set.univ wStar :=
  rfl

@[simp, grind =]
theorem isGlobalMinimizer_iff (H : Hierarchy N)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) :
    H.IsGlobalMinimizer F_loc wStar ↔ ∀ w, H.globalLoss F_loc wStar ≤ H.globalLoss F_loc w := by
  rw [H.isGlobalMinimizer_def, isMinOn_univ_iff]

/-! ### Dataset-Size-Weighted Formulation -/

/-- Total number of local training samples $D_n^u = \sum_{i \in \mathcal{S}(u)} D_i$ across all
devices in the subtree under node `u` at layer `n`. -/
@[expose]
def subtreeSamples (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ)
    {n : Fin (N + 1)} (u : H.Node n) : ℕ :=
  ∑ i ∈ H.subtreeDevices u, sampleSize i

theorem subtreeSamples_def (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ)
    {n : Fin (N + 1)} (u : H.Node n) :
    H.subtreeSamples sampleSize u = ∑ i ∈ H.subtreeDevices u, sampleSize i :=
  rfl

/-- Total number of training samples $\sum_{i=1}^{N_{\mathrm{tot}}} D_i$ across all devices. -/
@[expose]
def totalSamples (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ) : ℕ :=
  ∑ i : H.Node 0, sampleSize i

theorem totalSamples_def (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ) :
    H.totalSamples sampleSize = ∑ i : H.Node 0, sampleSize i :=
  rfl

@[simp, grind =]
theorem subtreeSamples_zero (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ) (i : H.Node 0) :
    H.subtreeSamples sampleSize i = sampleSize i := by
  rw [H.subtreeSamples_def]
  simp

@[simp, grind =]
theorem subtreeSamples_cloud (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ) :
    H.subtreeSamples sampleSize H.cloud = H.totalSamples sampleSize := by
  simp [subtreeSamples, totalSamples, H.subtreeDevices_cloud]

/-- Recursive child-sum identity for subtree sample counts
$D_{n+1}^u = \sum_{v \in \mathcal{C}_{n+1}^u} D_n^v$. -/
theorem subtreeSamples_succ_eq_sum_children (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ)
    (n : Fin N) (u : H.Node n.succ) :
    H.subtreeSamples sampleSize u = ∑ v ∈ H.children n u, H.subtreeSamples sampleSize v := by
  rw [subtreeSamples_def, H.subtreeDevices_succ_eq_biUnion n u, Finset.sum_biUnion]
  · rfl
  · intro v₁ _ v₂ _ hne
    exact H.disjoint_subtreeDevices hne

/-- Summing `subtreeSamples` over all nodes at any layer `n` recovers `totalSamples`. -/
theorem sum_subtreeSamples_eq_totalSamples (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ)
    (n : Fin (N + 1)) :
    (∑ u : H.Node n, H.subtreeSamples sampleSize u) = H.totalSamples sampleSize :=
  (H.sum_devices_eq_sum_subtreeDevices n sampleSize).symm

/-- When every device holds at least one training sample, `H.subtreeSamples sampleSize u > 0` for
all nodes `u`. -/
theorem subtreeSamples_pos (H : Hierarchy N) {sampleSize : H.Node 0 → ℕ}
    (hPos : ∀ i, 0 < sampleSize i) {n : Fin (N + 1)} (u : H.Node n) :
    0 < H.subtreeSamples sampleSize u := by
  obtain ⟨i, hi⟩ := H.subtreeDevices_nonempty u
  exact lt_of_lt_of_le (hPos i) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

/-- Strict positivity of `H.totalSamples sampleSize` when every device has positive sample size. -/
theorem totalSamples_pos (H : Hierarchy N) {sampleSize : H.Node 0 → ℕ}
    (hPos : ∀ i, 0 < sampleSize i) :
    0 < H.totalSamples sampleSize := by
  rw [← H.subtreeSamples_cloud]
  exact H.subtreeSamples_pos hPos H.cloud

@[simp]
theorem subtreeSamples_const (H : Hierarchy N) (D : ℕ) {n : Fin (N + 1)} (u : H.Node n) :
    H.subtreeSamples (fun _ ↦ D) u = H.deviceCount u * D := by
  simp [subtreeSamples, H.deviceCount_def]

@[simp]
theorem totalSamples_const (H : Hierarchy N) (D : ℕ) :
    H.totalSamples (fun _ ↦ D) = H.totalDevices * D := by
  simp [totalSamples, H.totalDevices_def]

/-- Dataset-size-weighted global empirical loss
$F_{\mathrm{wt}}(\mathbf{w}) = (\sum_i D_i)^{-1} \sum_i D_i F_i(\mathbf{w})$. -/
@[expose]
noncomputable def weightedGlobalLoss (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (H.totalSamples sampleSize : ℝ)⁻¹ * ∑ i : H.Node 0, (sampleSize i : ℝ) * F_loc i w

theorem weightedGlobalLoss_def (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    H.weightedGlobalLoss sampleSize F_loc w =
      (H.totalSamples sampleSize : ℝ)⁻¹ * ∑ i : H.Node 0, (sampleSize i : ℝ) * F_loc i w :=
  rfl

/-- Dataset-size-weighted recursive multi-layer aggregated loss, weighting each child node `v` of
`u` by `subtreeSamples v / subtreeSamples u`. -/
noncomputable def weightedAggregatedLoss (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    {n : Fin (N + 1)} (u : H.Node n) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Fin.induction
    (motive := fun k ↦ H.Node k → ℝ)
    (fun i ↦ F_loc i w)
    (fun k prev u' ↦
      ∑ v ∈ H.children k u',
        ((H.subtreeSamples sampleSize v : ℝ) / (H.subtreeSamples sampleSize u' : ℝ)) * prev v)
    n u

@[simp, grind =]
theorem weightedAggregatedLoss_zero (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : H.Node 0) (w : EuclideanSpace ℝ (Fin d)) :
    H.weightedAggregatedLoss sampleSize F_loc i w = F_loc i w :=
  (by simp [weightedAggregatedLoss] :
    H.weightedAggregatedLoss sampleSize F_loc i w = F_loc i w)

@[simp, grind =]
theorem weightedAggregatedLoss_succ (H : Hierarchy N) (sampleSize : H.Node 0 → ℕ)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin N) (u : H.Node k.succ) (w : EuclideanSpace ℝ (Fin d)) :
    H.weightedAggregatedLoss sampleSize F_loc u w =
      ∑ v ∈ H.children k u,
        ((H.subtreeSamples sampleSize v : ℝ) / (H.subtreeSamples sampleSize u : ℝ)) *
          H.weightedAggregatedLoss sampleSize F_loc v w :=
  (by simp [weightedAggregatedLoss] :
    H.weightedAggregatedLoss sampleSize F_loc u w =
      ∑ v ∈ H.children k u,
        ((H.subtreeSamples sampleSize v : ℝ) / (H.subtreeSamples sampleSize u : ℝ)) *
          H.weightedAggregatedLoss sampleSize F_loc v w)

/-- Closed-form subtree sample-weighted average formula for `weightedAggregatedLoss` when all
device sample sizes are positive. -/
theorem weightedAggregatedLoss_eq_subtree_weighted_avg (H : Hierarchy N)
    {sampleSize : H.Node 0 → ℕ} (hPos : ∀ i, 0 < sampleSize i)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    {n : Fin (N + 1)} (u : H.Node n) (w : EuclideanSpace ℝ (Fin d)) :
    H.weightedAggregatedLoss sampleSize F_loc u w =
      (H.subtreeSamples sampleSize u : ℝ)⁻¹ *
        ∑ i ∈ H.subtreeDevices u, (sampleSize i : ℝ) * F_loc i w := by
  induction n using Fin.induction with
  | zero =>
    have hi : (sampleSize u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hPos u).ne'
    simp [inv_mul_cancel_left₀ hi]
  | succ k ih =>
    rw [H.weightedAggregatedLoss_succ, H.subtreeDevices_succ_eq_biUnion k u, Finset.sum_biUnion,
      Finset.mul_sum]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [ih v]
      have hv : (H.subtreeSamples sampleSize v : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (H.subtreeSamples_pos hPos v).ne'
      calc
        ((H.subtreeSamples sampleSize v : ℝ) / (H.subtreeSamples sampleSize u : ℝ)) *
            ((H.subtreeSamples sampleSize v : ℝ)⁻¹ *
              ∑ i ∈ H.subtreeDevices v, (sampleSize i : ℝ) * F_loc i w)
          = ((H.subtreeSamples sampleSize v : ℝ) * (H.subtreeSamples sampleSize v : ℝ)⁻¹) *
              ((H.subtreeSamples sampleSize u : ℝ)⁻¹ *
                ∑ i ∈ H.subtreeDevices v, (sampleSize i : ℝ) * F_loc i w) := by
            ring
        _ = (H.subtreeSamples sampleSize u : ℝ)⁻¹ *
              ∑ i ∈ H.subtreeDevices v, (sampleSize i : ℝ) * F_loc i w := by
            rw [mul_inv_cancel₀ hv, one_mul]
    · intro v₁ _ v₂ _ hne
      exact H.disjoint_subtreeDevices hne

/-- Sample-weighted cloud aggregation coincides with `weightedGlobalLoss` whenever all device
sample sizes are positive. -/
theorem weightedAggregatedLoss_cloud_eq_weightedGlobalLoss (H : Hierarchy N)
    {sampleSize : H.Node 0 → ℕ} (hPos : ∀ i, 0 < sampleSize i)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    H.weightedAggregatedLoss sampleSize F_loc H.cloud w =
      H.weightedGlobalLoss sampleSize F_loc w := by
  rw [H.weightedAggregatedLoss_eq_subtree_weighted_avg hPos, H.subtreeSamples_cloud,
    H.subtreeDevices_cloud, weightedGlobalLoss_def]

/-- Top-edge-layer decomposition of `weightedGlobalLoss` for `0 < N` and positive sample sizes. -/
theorem topLayer_weighted_sum_weightedAggregatedLoss_eq_weightedGlobalLoss
    (H : Hierarchy N) (hN : 0 < N) {sampleSize : H.Node 0 → ℕ}
    (hPos : ∀ i, 0 < sampleSize i)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    (H.totalSamples sampleSize : ℝ)⁻¹ *
      ∑ u : H.Node ⟨N - 1, by omega⟩,
        (H.subtreeSamples sampleSize u : ℝ) *
          H.weightedAggregatedLoss sampleSize F_loc u w =
      H.weightedGlobalLoss sampleSize F_loc w := by
  rw [weightedGlobalLoss_def, H.sum_devices_eq_sum_subtreeDevices ⟨N - 1, by omega⟩]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hu : (H.subtreeSamples sampleSize u : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (H.subtreeSamples_pos hPos u).ne'
  rw [H.weightedAggregatedLoss_eq_subtree_weighted_avg hPos, ← mul_assoc,
    mul_inv_cancel₀ hu, one_mul]

/-- When all devices hold equal dataset size `D > 0`, `weightedGlobalLoss` coincides with the
uniform device-averaged `globalLoss`. -/
theorem weightedGlobalLoss_const_eq_globalLoss (H : Hierarchy N) {D : ℕ} (hD : 0 < D)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    H.weightedGlobalLoss (fun _ ↦ D) F_loc w = H.globalLoss F_loc w := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [weightedGlobalLoss_def, H.totalSamples_const, Nat.cast_mul, ← Finset.mul_sum, globalLoss_def]
  calc
    ((H.totalDevices : ℝ) * (D : ℝ))⁻¹ * ((D : ℝ) * ∑ i : H.Node 0, F_loc i w)
      = ((D : ℝ) * (D : ℝ)⁻¹) * ((H.totalDevices : ℝ)⁻¹ * ∑ i : H.Node 0, F_loc i w) := by
        rw [mul_inv]
        ring
    _ = (H.totalDevices : ℝ)⁻¹ * ∑ i : H.Node 0, F_loc i w := by
        rw [mul_inv_cancel₀ hDne, one_mul]

/-- When all devices hold equal dataset size `D > 0`, `weightedAggregatedLoss` coincides with
`aggregatedLoss` at every node and layer. -/
theorem weightedAggregatedLoss_const_eq_aggregatedLoss (H : Hierarchy N) {D : ℕ} (hD : 0 < D)
    (F_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    {n : Fin (N + 1)} (u : H.Node n) (w : EuclideanSpace ℝ (Fin d)) :
    H.weightedAggregatedLoss (fun _ ↦ D) F_loc u w = H.aggregatedLoss F_loc u w := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [H.weightedAggregatedLoss_eq_subtree_weighted_avg (fun _ ↦ hD),
    H.subtreeSamples_const, Nat.cast_mul, ← Finset.mul_sum, H.aggregatedLoss_eq_subtree_avg]
  calc
    ((H.deviceCount u : ℝ) * (D : ℝ))⁻¹ * ((D : ℝ) * ∑ i ∈ H.subtreeDevices u, F_loc i w)
      = ((D : ℝ) * (D : ℝ)⁻¹) *
          ((H.deviceCount u : ℝ)⁻¹ * ∑ i ∈ H.subtreeDevices u, F_loc i w) := by
        rw [mul_inv]
        ring
    _ = (H.deviceCount u : ℝ)⁻¹ * ∑ i ∈ H.subtreeDevices u, F_loc i w := by
        rw [mul_inv_cancel₀ hDne, one_mul]

/-- When each device's local loss is its empirical loss over nonempty local dataset `D_loc i`,
`weightedGlobalLoss` weighted by `(D_loc i).card` equals the pooled empirical sample average across
all devices. -/
theorem weightedGlobalLoss_localEmpiricalLoss_eq_pooled {Sample : Type*} (H : Hierarchy N)
    (ℓ : Sample → EuclideanSpace ℝ (Fin d) → ℝ)
    (D_loc : H.Node 0 → Finset Sample) (hNonempty : ∀ i, (D_loc i).Nonempty)
    (w : EuclideanSpace ℝ (Fin d)) :
    H.weightedGlobalLoss (fun i ↦ (D_loc i).card)
      (fun i ↦ localEmpiricalLoss ℓ (D_loc i)) w =
      (∑ i : H.Node 0, ((D_loc i).card : ℝ))⁻¹ *
        ∑ i : H.Node 0, ∑ s ∈ D_loc i, ℓ s w := by
  rw [weightedGlobalLoss_def H, totalSamples_def, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : ((D_loc i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hNonempty i).card_pos.ne'
  rw [localEmpiricalLoss_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end Hierarchy

export Hierarchy (globalLoss aggregatedLoss IsGlobalMinimizer
  subtreeSamples totalSamples weightedGlobalLoss weightedAggregatedLoss)

end LearningProblem

/-! ### Instantiated Benchmark Architectures -/

section Benchmarks

/-- Node counts `[11, 4, 2, 1]` across layers `0, 1, 2, 3` of the illustrative 3-layer hierarchy. -/
abbrev fig1LayerCount (n : Fin 4) : ℕ :=
  if n.val = 0 then 11
  else if n.val = 1 then 4
  else if n.val = 2 then 2
  else 1

/-- Raw parent-index assignment for the illustrative 3-layer network:
- Layer `0 → 1`: `{0, 1, 2} ↦ 0`, `{3} ↦ 1`, `{4, 5} ↦ 2`, `{6, 7, 8, 9, 10} ↦ 3`;
- Layer `1 → 2`: `{0, 1} ↦ 0`, `{2, 3} ↦ 1`;
- Layer `2 → 3`: `{0, 1} ↦ 0`. -/
@[expose]
def fig1ParentIdx (n i : ℕ) : ℕ :=
  if n = 0 then
    if i < 3 then 0 else if i = 3 then 1 else if i < 6 then 2 else 3
  else if n = 1 then
    if i < 2 then 0 else 1
  else 0

private theorem fig1ParentIdx_lt (m i : ℕ) (hm : m < 3) :
    fig1ParentIdx m i <
      if m + 1 = 0 then 11 else if m + 1 = 1 then 4 else if m + 1 = 2 then 2 else 1 := by
  rcases m with _ | _ | _ | m
  · simp only [fig1ParentIdx]
    repeat' split_ifs
    all_goals omega
  · simp only [fig1ParentIdx]
    repeat' split_ifs
    all_goals omega
  · simp [fig1ParentIdx]
  · omega

/-- Typed parent assignments between adjacent layers of `fig1Hierarchy`. -/
@[expose]
def fig1Parent (n : Fin 3) (v : Fin (fig1LayerCount n.castSucc)) :
    Fin (fig1LayerCount n.succ) :=
  ⟨fig1ParentIdx n.val v.val, by exact fig1ParentIdx_lt n.val v.val n.isLt⟩

/-- Concrete 3-layer hierarchical network with `11` devices, `4` layer-1 edge servers, `2` layer-2
edge servers, and `1` cloud server, exhibiting heterogeneous subtree sizes `3, 1, 2, 5` at layer 1
and `4, 7` at layer 2. -/
@[expose]
def fig1Hierarchy : Hierarchy 3 where
  Node n := Fin (fig1LayerCount n)
  instFintype _ := inferInstance
  instDecidableEq _ := inferInstance
  nonempty_devices := ⟨0⟩
  uniqueCloud :=
    { default := ⟨0, by decide⟩
      uniq := by
        intro u
        have hu : u.val < 1 := u.isLt
        exact Fin.ext (Nat.lt_one_iff.mp hu) }
  parent := fig1Parent
  parent_surjective := by decide

/-- Total device count $N_{\mathrm{tot}} = 11$ for `fig1Hierarchy`. -/
theorem fig1Hierarchy_totalDevices : fig1Hierarchy.totalDevices = 11 := by
  decide

/-- Layer-1 edge server count $C_1 = 4$ for `fig1Hierarchy`. -/
theorem fig1Hierarchy_layerCard_one : fig1Hierarchy.layerCard 1 = 4 := by
  decide

/-- Layer-2 edge server count $C_2 = 2$ for `fig1Hierarchy`. -/
theorem fig1Hierarchy_layerCard_two : fig1Hierarchy.layerCard 2 = 2 := by
  decide

/-- Cloud layer server count $C_3 = 1$ for `fig1Hierarchy`. -/
theorem fig1Hierarchy_layerCard_three : fig1Hierarchy.layerCard 3 = 1 := by
  decide

/-- Subtree device counts $(|\mathcal{C}_1^1|, |\mathcal{C}_1^2|, |\mathcal{C}_1^3|,
|\mathcal{C}_1^4|) = (3, 1, 2, 5)$ at layer 1 of `fig1Hierarchy`. -/
theorem fig1Hierarchy_layer1_deviceCounts :
    fig1Hierarchy.deviceCount (n := 1) (0 : Fin 4) = 3 ∧
    fig1Hierarchy.deviceCount (n := 1) (1 : Fin 4) = 1 ∧
    fig1Hierarchy.deviceCount (n := 1) (2 : Fin 4) = 2 ∧
    fig1Hierarchy.deviceCount (n := 1) (3 : Fin 4) = 5 := by
  decide

/-- Subtree device counts $(|\mathcal{C}_2^1|, |\mathcal{C}_2^2|) = (4, 7)$ at layer 2 of
`fig1Hierarchy`. -/
theorem fig1Hierarchy_layer2_deviceCounts :
    fig1Hierarchy.deviceCount (n := 2) (0 : Fin 2) = 4 ∧
    fig1Hierarchy.deviceCount (n := 2) (1 : Fin 2) = 7 := by
  decide

/-- Recursive suffix product of branching factors computing the node count at layer `k` of a
uniform-branching hierarchy. -/
@[expose]
def uniformLayerCountAux : (N : ℕ) → (Fin N → ℕ) → ℕ → ℕ
  | 0, _, _ => 1
  | M + 1, b, 0 => b 0 * uniformLayerCountAux M (fun i ↦ b i.succ) 0
  | M + 1, b, k + 1 => uniformLayerCountAux M (fun i ↦ b i.succ) k

/-- Node count at layer `k` of an `N`-layer uniform-branching hierarchy with per-layer child-to-
parent branching factors `branching : Fin N → ℕ` and a single cloud server at layer `N`. -/
@[expose]
def uniformLayerCount {N : ℕ} (branching : Fin N → ℕ) (k : Fin (N + 1)) : ℕ :=
  uniformLayerCountAux N branching k.val

private theorem uniformLayerCountAux_step :
    ∀ (N : ℕ) (b : Fin N → ℕ) (n : Fin N),
      uniformLayerCountAux N b n.val = b n * uniformLayerCountAux N b (n.val + 1)
  | 0, _, n => Fin.elim0 n
  | M + 1, b, n => by
    refine Fin.cases ?_ (fun m ↦ ?_) n
    · rfl
    · exact uniformLayerCountAux_step M (fun i ↦ b i.succ) m

/-- Multiplicative step relation `uniformLayerCount branching n.castSucc = branching n *
uniformLayerCount branching n.succ` between adjacent layers. -/
theorem uniformLayerCount_castSucc {N : ℕ} (branching : Fin N → ℕ) (n : Fin N) :
    uniformLayerCount branching n.castSucc =
      branching n * uniformLayerCount branching n.succ :=
  uniformLayerCountAux_step N branching n

private theorem uniformLayerCountAux_last :
    ∀ (N : ℕ) (b : Fin N → ℕ), uniformLayerCountAux N b N = 1
  | 0, _ => rfl
  | M + 1, b => uniformLayerCountAux_last M (fun i ↦ b i.succ)

/-- The top cloud layer of a uniform-branching hierarchy always has cardinality `1`. -/
@[simp, grind =]
theorem uniformLayerCount_last {N : ℕ} (branching : Fin N → ℕ) :
    uniformLayerCount branching (Fin.last N) = 1 :=
  uniformLayerCountAux_last N branching

private theorem uniformLayerCountAux_pos :
    ∀ (N : ℕ) {b : Fin N → ℕ} (_ : ∀ n, 0 < b n) (k : ℕ), 0 < uniformLayerCountAux N b k
  | 0, _, _, _ => Nat.one_pos
  | M + 1, _, hb, 0 =>
    Nat.mul_pos (hb 0) (uniformLayerCountAux_pos M (fun i ↦ hb i.succ) 0)
  | M + 1, _, hb, k + 1 =>
    uniformLayerCountAux_pos M (fun i ↦ hb i.succ) k

/-- Strict positivity of `uniformLayerCount branching k` when all branching factors are positive. -/
theorem uniformLayerCount_pos {N : ℕ} {branching : Fin N → ℕ}
    (hPos : ∀ n, 0 < branching n) (k : Fin (N + 1)) :
    0 < uniformLayerCount branching k :=
  uniformLayerCountAux_pos N hPos k.val

/-- General `N`-layer uniform-branching hierarchy where each node `v` at layer `n` connects to
parent `v / branching n` at layer `n + 1`, grouping consecutive blocks of `branching n` nodes
under each server. -/
@[expose]
def uniformBranchingHierarchy {N : ℕ} (branching : Fin N → ℕ)
    (hPos : ∀ n, 0 < branching n) : Hierarchy N where
  Node k := Fin (uniformLayerCount branching k)
  instFintype _ := inferInstance
  instDecidableEq _ := inferInstance
  nonempty_devices := ⟨⟨0, uniformLayerCount_pos hPos 0⟩⟩
  uniqueCloud :=
    { default := ⟨0, uniformLayerCount_pos hPos (Fin.last N)⟩
      uniq := by
        intro u
        have hu : u.val < 1 := u.isLt.trans_eq (uniformLayerCount_last branching)
        exact Fin.ext (Nat.lt_one_iff.mp hu) }
  parent n v :=
    ⟨v.val / branching n, by
      rw [Nat.div_lt_iff_lt_mul (hPos n), mul_comm, ← uniformLayerCount_castSucc]
      exact v.isLt⟩
  parent_surjective := by
    intro n u
    have hlt : u.val * branching n < uniformLayerCount branching n.castSucc := by
      rw [uniformLayerCount_castSucc, mul_comm]
      exact Nat.mul_lt_mul_of_pos_left u.isLt (hPos n)
    refine ⟨⟨u.val * branching n, hlt⟩, ?_⟩
    exact Fin.ext (Nat.mul_div_cancel u.val (hPos n))

@[simp, grind =]
theorem uniformBranchingHierarchy_layerCard {N : ℕ} (branching : Fin N → ℕ)
    (hPos : ∀ n, 0 < branching n) (k : Fin (N + 1)) :
    (uniformBranchingHierarchy branching hPos).layerCard k = uniformLayerCount branching k :=
  Fintype.card_fin _

@[simp, grind =]
theorem uniformBranchingHierarchy_totalDevices {N : ℕ} (branching : Fin N → ℕ)
    (hPos : ∀ n, 0 < branching n) :
    (uniformBranchingHierarchy branching hPos).totalDevices = uniformLayerCount branching 0 :=
  Fintype.card_fin _

/-- Every server at layer `n + 1` in `uniformBranchingHierarchy branching hPos` has exactly
`branching n` connected child nodes at layer `n`. -/
theorem uniformBranchingHierarchy_card_children {N : ℕ} (branching : Fin N → ℕ)
    (hPos : ∀ n, 0 < branching n) (n : Fin N)
    (u : (uniformBranchingHierarchy branching hPos).Node n.succ) :
    ((uniformBranchingHierarchy branching hPos).children n u).card = branching n := by
  let uFin : Fin (uniformLayerCount branching n.succ) := u
  let emb : Fin (branching n) ↪ (uniformBranchingHierarchy branching hPos).Node n.castSucc :=
    { toFun := fun r ↦
        (⟨uFin.val * branching n + r.val, by
          rw [uniformLayerCount_castSucc]
          have hu : uFin.val + 1 ≤ uniformLayerCount branching n.succ := uFin.isLt
          have hr : r.val < branching n := r.isLt
          nlinarith⟩ : Fin (uniformLayerCount branching n.castSucc))
      inj' := by
        intro r₁ r₂ h
        have hv : uFin.val * branching n + r₁.val = uFin.val * branching n + r₂.val :=
          congrArg Fin.val h
        exact Fin.ext (by omega) }
  have heq : (uniformBranchingHierarchy branching hPos).children n u = Finset.univ.map emb := by
    ext v
    let vFin : Fin (uniformLayerCount branching n.castSucc) := v
    simp only [Hierarchy.mem_children_iff, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hv
      have hdiv : vFin.val / branching n = uFin.val := congrArg Fin.val hv
      refine ⟨⟨vFin.val % branching n, Nat.mod_lt _ (hPos n)⟩, ?_⟩
      refine Fin.ext ?_
      change uFin.val * branching n + vFin.val % branching n = vFin.val
      rw [← hdiv, mul_comm, Nat.div_add_mod]
    · rintro ⟨r, rfl⟩
      refine Fin.ext ?_
      change (uFin.val * branching n + r.val) / branching n = uFin.val
      rw [mul_comm, Nat.mul_add_div (hPos n), Nat.div_eq_of_lt r.isLt, add_zero]
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Prefix product of branching factors giving the uniform subtree device count at layer `k` in
`uniformBranchingHierarchy branching hPos`. -/
@[expose]
def uniformDeviceCount {N : ℕ} (branching : Fin N → ℕ) (k : Fin (N + 1)) : ℕ :=
  Fin.induction 1 (fun n prev ↦ branching n * prev) k

@[simp, grind =]
theorem uniformDeviceCount_zero {N : ℕ} (branching : Fin N → ℕ) :
    uniformDeviceCount branching 0 = 1 :=
  rfl

@[simp, grind =]
theorem uniformDeviceCount_succ {N : ℕ} (branching : Fin N → ℕ) (n : Fin N) :
    uniformDeviceCount branching n.succ = branching n * uniformDeviceCount branching n.castSucc :=
  Fin.induction_succ _ _ n

/-- Every node `u` at layer `k` of `uniformBranchingHierarchy branching hPos` governs the exact
same number of devices `uniformDeviceCount branching k`. -/
@[simp, grind =]
theorem uniformBranchingHierarchy_deviceCount {N : ℕ} (branching : Fin N → ℕ)
    (hPos : ∀ n, 0 < branching n) {k : Fin (N + 1)}
    (u : (uniformBranchingHierarchy branching hPos).Node k) :
    (uniformBranchingHierarchy branching hPos).deviceCount u = uniformDeviceCount branching k := by
  induction k using Fin.induction with
  | zero =>
    simp
  | succ n ih =>
    rw [Hierarchy.deviceCount_succ_eq_sum_children, uniformDeviceCount_succ]
    have hconst :
        (∑ v ∈ (uniformBranchingHierarchy branching hPos).children n u,
          (uniformBranchingHierarchy branching hPos).deviceCount v) =
          ∑ _v ∈ (uniformBranchingHierarchy branching hPos).children n u,
            uniformDeviceCount branching n.castSucc :=
      Finset.sum_congr rfl fun v _ ↦ ih v
    rw [hconst, Finset.sum_const, smul_eq_mul,
      uniformBranchingHierarchy_card_children branching hPos n u]

/-- Baseline 6-layer experimental hierarchy on `96` devices (`96 → 32 → 16 → 8 → 4 → 2 → 1`),
with 3-to-1 device-to-edge grouping at layer 1 and 2-to-1 server grouping across layers 2–6. -/
def exp6LayerHierarchy : Hierarchy 6 :=
  uniformBranchingHierarchy ![3, 2, 2, 2, 2, 2] (by decide)

/-- Exact layer cardinalities `(96, 32, 16, 8, 4, 2, 1)` of `exp6LayerHierarchy`. -/
theorem exp6LayerHierarchy_layerCards :
    exp6LayerHierarchy.totalDevices = 96 ∧
    exp6LayerHierarchy.layerCard 1 = 32 ∧
    exp6LayerHierarchy.layerCard 2 = 16 ∧
    exp6LayerHierarchy.layerCard 3 = 8 ∧
    exp6LayerHierarchy.layerCard 4 = 4 ∧
    exp6LayerHierarchy.layerCard 5 = 2 ∧
    exp6LayerHierarchy.layerCard 6 = 1 := by
  simp [exp6LayerHierarchy, uniformLayerCount, uniformLayerCountAux]

/-- Reduced 4-layer experimental hierarchy on `96` devices (`96 → 8 → 4 → 2 → 1`) obtained by
removing the bottom two edge layers so groups of `12` devices connect to `8` edge servers. -/
def exp4LayerHierarchy : Hierarchy 4 :=
  uniformBranchingHierarchy ![12, 2, 2, 2] (by decide)

/-- Exact layer cardinalities `(96, 8, 4, 2, 1)` of `exp4LayerHierarchy`. -/
theorem exp4LayerHierarchy_layerCards :
    exp4LayerHierarchy.totalDevices = 96 ∧
    exp4LayerHierarchy.layerCard 1 = 8 ∧
    exp4LayerHierarchy.layerCard 2 = 4 ∧
    exp4LayerHierarchy.layerCard 3 = 2 ∧
    exp4LayerHierarchy.layerCard 4 = 1 := by
  simp [exp4LayerHierarchy, uniformLayerCount, uniformLayerCountAux]

/-- Reduced 3-layer experimental hierarchy on `96` devices (`96 → 4 → 2 → 1`) with `24` devices
per first-tier edge server. -/
def exp3LayerHierarchy : Hierarchy 3 :=
  uniformBranchingHierarchy ![24, 2, 2] (by decide)

/-- Exact layer cardinalities `(96, 4, 2, 1)` of `exp3LayerHierarchy`. -/
theorem exp3LayerHierarchy_layerCards :
    exp3LayerHierarchy.totalDevices = 96 ∧
    exp3LayerHierarchy.layerCard 1 = 4 ∧
    exp3LayerHierarchy.layerCard 2 = 2 ∧
    exp3LayerHierarchy.layerCard 3 = 1 := by
  simp [exp3LayerHierarchy, uniformLayerCount, uniformLayerCountAux]

/-- Reduced 2-layer baseline hierarchy on `96` devices (`96 → 2 → 1`) with `48` devices per edge
server. -/
def exp2LayerHierarchy : Hierarchy 2 :=
  uniformBranchingHierarchy ![48, 2] (by decide)

/-- Exact layer cardinalities `(96, 2, 1)` of `exp2LayerHierarchy`. -/
theorem exp2LayerHierarchy_layerCards :
    exp2LayerHierarchy.totalDevices = 96 ∧
    exp2LayerHierarchy.layerCard 1 = 2 ∧
    exp2LayerHierarchy.layerCard 2 = 1 := by
  simp [exp2LayerHierarchy, uniformLayerCount, uniformLayerCountAux]

/-- Flat 1-layer federated learning baseline on `96` devices (`96 → 1`) with all devices connected
directly to the cloud server. -/
def exp1LayerHierarchy : Hierarchy 1 :=
  uniformBranchingHierarchy ![96] (by decide)

/-- Exact layer cardinalities `(96, 1)` of `exp1LayerHierarchy`. -/
theorem exp1LayerHierarchy_layerCards :
    exp1LayerHierarchy.totalDevices = 96 ∧
    exp1LayerHierarchy.layerCard 1 = 1 := by
  simp [exp1LayerHierarchy, uniformLayerCount, uniformLayerCountAux]

end Benchmarks

end Papers.arxiv_2505_08145
