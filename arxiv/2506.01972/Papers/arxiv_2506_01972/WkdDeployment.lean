module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziye Jia, Can Cui, Chao Dong, Qihui Wu,
   Zhuang Ling, Dusit Niyato, Zhu Han, "Distributionally Robust Optimization for Aerial
   Multi-access Edge Computing via Cooperation of UAVs and HAPs", arXiv:2506.01972 (v1),
   https://arxiv.org/abs/2506.01972v1, DOI: https://doi.org/10.1109/TMC.2025.3571023. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import PaperLib.Statistics.Clustering.KMeans
public import Papers.arxiv_2506_01972.SystemModel

/-!
# Weighted K-Means Multi-UAV Deployment (WKD, Algorithm 1)

Formalization of Section IV-A (Algorithm 1) of `arXiv:2506.01972v1`, bridged to the canonical
clustering and generalized Lloyd iteration library (`PaperLib.Statistics.Clustering.KMeans` and
`PaperLib.Statistics.Clustering.GeneralizedVoronoi`):
- Task importance weight coefficients $\iota_m = \varsigma_1 L_m + \varsigma_2 c_m +
  \frac{1 - \varsigma_1 - \varsigma_2}{T_m^{\max}}$ (`wkdTaskWeight`);
- Weighted cluster centroid update (`wkdCentroid`) and empty-cluster-safe
  centroid update (`wkdSafeCentroid`), exact coordinatewise bias-variance decomposition
  (`wkdCentroid_coord_sq_decomp`), centroid optimality (`wkdCentroid_minimizes_weightedSqDist`),
  and deployment box preservation (`wkdCentroid_mem_deployBox`, `wkdSafeCentroid_mem_deployBox`);
- Exact equivalence between Voronoi assignment for the weighted 3D squared distance loss
  `wkdPairLoss` and nearest-UAV 3D Euclidean distance `guUavDist`;
- Lloyd alternating-minimization step `wkdLloydStep` via `ProbabilityTheory.lloydGenStep`,
  monotone energy descent (`antitone_wkdObjective_iterate`), and finite stabilization to a
  fixed-point generalized CVT (`exists_isGenCVTStopped_wkdLloydStep`);
- Cluster-partition bridge via `ProbabilityTheory.IsClusterPartition` and binary single-UAV
  connection matrix `wkdConnectionMatrix`.

## Main declarations

- `Papers.arxiv_2506_01972.wkdTaskWeight`, `Papers.arxiv_2506_01972.wkdTaskWeight_pos`:
  task importance weights.
- `Papers.arxiv_2506_01972.wkdCentroid`, `Papers.arxiv_2506_01972.wkdSafeCentroid`,
  `Papers.arxiv_2506_01972.wkdCentroid_minimizes_weightedSqDist`,
  `Papers.arxiv_2506_01972.wkdCentroid_mem_deployBox`,
  `Papers.arxiv_2506_01972.wkdSafeCentroid_mem_deployBox`: weighted centroid update and box
  invariance.
- `Papers.arxiv_2506_01972.wkdDeployBox`, `Papers.arxiv_2506_01972.wkdPairLoss`,
  `Papers.arxiv_2506_01972.wkdAssign`, `Papers.arxiv_2506_01972.wkdLloydStep`,
  `Papers.arxiv_2506_01972.wkdObjective`,
  `Papers.arxiv_2506_01972.antitone_wkdObjective_iterate`,
  `Papers.arxiv_2506_01972.exists_isGenCVTStopped_wkdLloydStep`: bridge to
  `ProbabilityTheory.lloydGenStep`, monotone descent, and finite stabilization.
- `Papers.arxiv_2506_01972.wkdConnectionMatrix`,
  `Papers.arxiv_2506_01972.isBinaryMatrix_wkdConnectionMatrix`,
  `Papers.arxiv_2506_01972.isSingleUavAssigned_wkdConnectionMatrix`: GU-UAV connection matrix
  from Algorithm 1.

## Source correspondence

- `final.tex`, Section IV-A, Algorithm 1.

## Formalization Notes

None in Section IV-A.
-/

public section

namespace Papers.arxiv_2506_01972

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

section WeightedKMeansDeployment

variable {M N : ℕ}

/-- Task importance weight coefficient `\iota_m = \varsigma_1 L_m + \varsigma_2 c_m +
\frac{1 - \varsigma_1 - \varsigma_2}{T_m^{max}}` in the WKD algorithm. -/
noncomputable def wkdTaskWeight (ς₁ ς₂ : ℝ) (L c T_max : Fin M → ℝ) (m : Fin M) : ℝ :=
  ς₁ * L m + ς₂ * c m + (1 - ς₁ - ς₂) / T_max m

/-- Definitional unfolding of `wkdTaskWeight`. -/
theorem wkdTaskWeight_def (ς₁ ς₂ : ℝ) (L c T_max : Fin M → ℝ) (m : Fin M) :
    wkdTaskWeight ς₁ ς₂ L c T_max m = ς₁ * L m + ς₂ * c m + (1 - ς₁ - ς₂) / T_max m := by
  rw [wkdTaskWeight]

/-- When `0 ≤ ς₁`, `0 ≤ ς₂`, `ς₁ + ς₂ ≤ 1`, and `L m, c m, T_max m > 0`, the WKD task weight
`wkdTaskWeight ς₁ ς₂ L c T_max m` is strictly positive. -/
theorem wkdTaskWeight_pos {ς₁ ς₂ : ℝ} (hς1 : 0 ≤ ς₁) (hς2 : 0 ≤ ς₂) (hς12 : ς₁ + ς₂ ≤ 1)
    {L c T_max : Fin M → ℝ} {m : Fin M}
    (hL : 0 < L m) (hc : 0 < c m) (hT : 0 < T_max m) :
    0 < wkdTaskWeight ς₁ ς₂ L c T_max m := by
  rw [wkdTaskWeight_def]
  rcases eq_or_lt_of_le hς12 with hsum | hlt
  · have hpos : 0 < ς₁ * L m + ς₂ * c m := by
      rcases eq_or_lt_of_le hς1 with rfl | h1pos
      · have h2 : ς₂ = 1 := by linarith
        rw [h2]; positivity
      · exact add_pos_of_pos_of_nonneg (mul_pos h1pos hL) (mul_nonneg hς2 hc.le)
    have hdiv0 : (1 - ς₁ - ς₂) / T_max m = 0 := by
      have : 1 - ς₁ - ς₂ = 0 := by linarith
      simp [this]
    linarith
  · exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg hς1 hL.le) (mul_nonneg hς2 hc.le))
      (div_pos (by linarith) hT)

/-- Weighted cluster center update:
`v_n = \frac{\sum_{m \in \mathcal{U}_n} \iota_m \mathbf{w}_m}{\sum_{m \in \mathcal{U}_n} \iota_m}`.
-/
noncomputable def wkdCentroid (U_n : Finset (Fin M)) (ι : Fin M → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (∑ m ∈ U_n, ι m)⁻¹ • ∑ m ∈ U_n, ι m • w m

/-- Definitional unfolding of `wkdCentroid`. -/
theorem wkdCentroid_def (U_n : Finset (Fin M)) (ι : Fin M → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) :
    wkdCentroid U_n ι w = (∑ m ∈ U_n, ι m)⁻¹ • ∑ m ∈ U_n, ι m • w m := by
  rw [wkdCentroid]

/-- Coordinatewise evaluation of `wkdCentroid`:
`wkdCentroid U_n ι w i = (∑ m ∈ U_n, ι m * w m i) / (∑ m ∈ U_n, ι m)`. -/
@[simp, grind =]
theorem wkdCentroid_apply (U_n : Finset (Fin M)) (ι : Fin M → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    wkdCentroid U_n ι w i = (∑ m ∈ U_n, ι m * w m i) / (∑ m ∈ U_n, ι m) := by
  rw [wkdCentroid_def, div_eq_inv_mul]
  simp [Finset.sum_apply]

/-- Empty-cluster-guarded WKD centroid update: coincides with `wkdCentroid` whenever
`∑ m ∈ U_n, ι m ≠ 0`, and preserves `fallback` inside the deployment box when `U_n` has zero
total weight. -/
noncomputable def wkdSafeCentroid (fallback : EuclideanSpace ℝ (Fin 2)) (U_n : Finset (Fin M))
    (ι : Fin M → ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ∑ m ∈ U_n, ι m = 0 then fallback else wkdCentroid U_n ι w

/-- Definitional unfolding of `wkdSafeCentroid`. -/
theorem wkdSafeCentroid_def (fallback : EuclideanSpace ℝ (Fin 2)) (U_n : Finset (Fin M))
    (ι : Fin M → ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2)) :
    wkdSafeCentroid fallback U_n ι w =
      if ∑ m ∈ U_n, ι m = 0 then fallback else wkdCentroid U_n ι w := by
  rw [wkdSafeCentroid]

/-- Weighted centroid bias-variance decomposition for each coordinate `i : Fin 2`: whenever
`∑ m ∈ U_n, ι m ≠ 0`, for any candidate coordinate `x : ℝ`,
`∑ m ∈ U_n, ι m * (w m i - x)^2 = ∑ m ∈ U_n, ι m * (w m i - v_n i)^2 +
(∑ m ∈ U_n, ι m) * (x - v_n i)^2`. -/
theorem wkdCentroid_coord_sq_decomp (U_n : Finset (Fin M)) (ι : Fin M → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) (i : Fin 2)
    (hW : ∑ m ∈ U_n, ι m ≠ 0) (x : ℝ) :
    (∑ m ∈ U_n, ι m * (w m i - x) ^ 2) =
      (∑ m ∈ U_n, ι m * (w m i - wkdCentroid U_n ι w i) ^ 2) +
        (∑ m ∈ U_n, ι m) * (x - wkdCentroid U_n ι w i) ^ 2 := by
  let c := wkdCentroid U_n ι w i
  let W := ∑ m ∈ U_n, ι m
  have hcW : ∑ m ∈ U_n, ι m * w m i = W * c := by
    dsimp [c, W]
    rw [wkdCentroid_apply, mul_div_cancel₀ _ hW]
  have hcross : ∑ m ∈ U_n, ι m * (w m i - c) = 0 := by
    have hsplit : (∑ m ∈ U_n, ι m * (w m i - c)) =
        (∑ m ∈ U_n, ι m * w m i) - W * c := by
      dsimp [W]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have hexp : (∑ m ∈ U_n, ι m * (w m i - x) ^ 2) =
      (∑ m ∈ U_n, ι m * (w m i - c) ^ 2) -
        2 * (x - c) * (∑ m ∈ U_n, ι m * (w m i - c)) +
        W * (x - c) ^ 2 := by
    dsimp [W]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  change (∑ m ∈ U_n, ι m * (w m i - x) ^ 2) =
    (∑ m ∈ U_n, ι m * (w m i - c) ^ 2) + W * (x - c) ^ 2
  rw [hexp, hcross, mul_zero, sub_zero]

/-- Optimality of the WKD cluster center update: for any cluster `U_n` with
positive total weight `0 < ∑ m ∈ U_n, ι m` and any candidate horizontal UAV position
`v : EuclideanSpace ℝ (Fin 2)` at altitude `z_n : ℝ`, the weighted sum of squared 3D G2U distances
at `wkdCentroid U_n ι w` is at most that at `v`. -/
theorem wkdCentroid_minimizes_weightedSqDist (U_n : Finset (Fin M)) (ι : Fin M → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) (z_n : ℝ)
    (hW : 0 < ∑ m ∈ U_n, ι m) (v : EuclideanSpace ℝ (Fin 2)) :
    (∑ m ∈ U_n, ι m *
        ((w m 0 - wkdCentroid U_n ι w 0) ^ 2 +
          (w m 1 - wkdCentroid U_n ι w 1) ^ 2 + z_n ^ 2)) ≤
      (∑ m ∈ U_n, ι m * ((w m 0 - v 0) ^ 2 + (w m 1 - v 1) ^ 2 + z_n ^ 2)) := by
  have h0 := wkdCentroid_coord_sq_decomp U_n ι w 0 hW.ne' (v 0)
  have h1 := wkdCentroid_coord_sq_decomp U_n ι w 1 hW.ne' (v 1)
  have hsplit : ∀ u : EuclideanSpace ℝ (Fin 2),
      (∑ m ∈ U_n, ι m * ((w m 0 - u 0) ^ 2 + (w m 1 - u 1) ^ 2 + z_n ^ 2)) =
        (∑ m ∈ U_n, ι m * (w m 0 - u 0) ^ 2) +
          (∑ m ∈ U_n, ι m * (w m 1 - u 1) ^ 2) +
          (∑ m ∈ U_n, ι m * z_n ^ 2) := fun u ↦ by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit (wkdCentroid U_n ι w), hsplit v, h0, h1]
  have hnn0 : 0 ≤ (∑ m ∈ U_n, ι m) * (v 0 - wkdCentroid U_n ι w 0) ^ 2 :=
    mul_nonneg hW.le (sq_nonneg _)
  have hnn1 : 0 ≤ (∑ m ∈ U_n, ι m) * (v 1 - wkdCentroid U_n ι w 1) ^ 2 :=
    mul_nonneg hW.le (sq_nonneg _)
  linarith

/-- Horizontal deployment rectangle `[X_min, X_max] × [Y_min, Y_max]`. -/
def wkdDeployBox (X_min X_max Y_min Y_max : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | X_min ≤ v 0 ∧ v 0 ≤ X_max ∧ Y_min ≤ v 1 ∧ v 1 ≤ Y_max}

/-- Definitional unfolding of `wkdDeployBox`. -/
theorem wkdDeployBox_def (X_min X_max Y_min Y_max : ℝ) :
    wkdDeployBox X_min X_max Y_min Y_max =
      {v | X_min ≤ v 0 ∧ v 0 ≤ X_max ∧ Y_min ≤ v 1 ∧ v 1 ≤ Y_max} := by
  rw [wkdDeployBox]

@[simp, grind =]
theorem mem_wkdDeployBox_iff {X_min X_max Y_min Y_max : ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ wkdDeployBox X_min X_max Y_min Y_max ↔
      X_min ≤ v 0 ∧ v 0 ≤ X_max ∧ Y_min ≤ v 1 ∧ v 1 ≤ Y_max := by
  rw [wkdDeployBox_def]; rfl

/-- `IsUavInDeployBox` holds iff every UAV coordinate lies in `wkdDeployBox`. -/
theorem isUavInDeployBox_iff_forall_mem (v : Fin N → EuclideanSpace ℝ (Fin 2))
    (X_min X_max Y_min Y_max : ℝ) :
    IsUavInDeployBox v X_min X_max Y_min Y_max ↔
      ∀ n : Fin N, v n ∈ wkdDeployBox X_min X_max Y_min Y_max := by
  simp only [isUavInDeployBox_iff, mem_wkdDeployBox_iff]

/-- Deployment box invariance of the WKD cluster centroid (Eq. (25) → Eq. (24e)):
if every GU `m ∈ U_n` has nonnegative weight `0 ≤ ι m`, total cluster weight is positive, and all
GUs in `U_n` lie in `[X_min, X_max] × [Y_min, Y_max]`, then `wkdCentroid U_n ι w` also lies in
`wkdDeployBox X_min X_max Y_min Y_max`. -/
theorem wkdCentroid_mem_deployBox (U_n : Finset (Fin M)) (ι : Fin M → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) (X_min X_max Y_min Y_max : ℝ)
    (hι : ∀ m ∈ U_n, 0 ≤ ι m) (hW : 0 < ∑ m ∈ U_n, ι m)
    (hw : ∀ m ∈ U_n, w m ∈ wkdDeployBox X_min X_max Y_min Y_max) :
    wkdCentroid U_n ι w ∈ wkdDeployBox X_min X_max Y_min Y_max := by
  simp only [mem_wkdDeployBox_iff, wkdCentroid_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hW, Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ by
      rw [mul_comm X_min]
      exact mul_le_mul_of_nonneg_left (mem_wkdDeployBox_iff.mp (hw m hm)).1 (hι m hm)
  · rw [div_le_iff₀ hW, Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ by
      rw [mul_comm X_max]
      exact mul_le_mul_of_nonneg_left (mem_wkdDeployBox_iff.mp (hw m hm)).2.1 (hι m hm)
  · rw [le_div_iff₀ hW, Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ by
      rw [mul_comm Y_min]
      exact mul_le_mul_of_nonneg_left (mem_wkdDeployBox_iff.mp (hw m hm)).2.2.1 (hι m hm)
  · rw [div_le_iff₀ hW, Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ by
      rw [mul_comm Y_max]
      exact mul_le_mul_of_nonneg_left (mem_wkdDeployBox_iff.mp (hw m hm)).2.2.2 (hι m hm)

/-- Deployment box invariance of `wkdSafeCentroid` across all subsets `U_n : Finset (Fin M)`,
including empty clusters. -/
theorem wkdSafeCentroid_mem_deployBox (fallback : EuclideanSpace ℝ (Fin 2))
    (U_n : Finset (Fin M)) (ι : Fin M → ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (X_min X_max Y_min Y_max : ℝ)
    (hfb : fallback ∈ wkdDeployBox X_min X_max Y_min Y_max)
    (hι : ∀ m ∈ U_n, 0 ≤ ι m)
    (hw : ∀ m ∈ U_n, w m ∈ wkdDeployBox X_min X_max Y_min Y_max) :
    wkdSafeCentroid fallback U_n ι w ∈ wkdDeployBox X_min X_max Y_min Y_max := by
  rw [wkdSafeCentroid_def]
  split_ifs with hW0
  · exact hfb
  · have hWpos : 0 < ∑ m ∈ U_n, ι m :=
      lt_of_le_of_ne (Finset.sum_nonneg hι) (Ne.symm hW0)
    exact wkdCentroid_mem_deployBox U_n ι w X_min X_max Y_min Y_max hι hWpos hw

/-- Weighted 3D squared-distance clustering dissimilarity functional for WKD, mapping a weighted
GU point `pt = (w_m, ι_m)` and candidate UAV horizontal location `v_n` at common altitude `z₀` to
`ι_m * (dist w_m v_n ^ 2 + z₀ ^ 2)`. -/
noncomputable def wkdPairLoss (z₀ : ℝ) (pt : EuclideanSpace ℝ (Fin 2) × ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pt.2 * (dist pt.1 v ^ 2 + z₀ ^ 2)

/-- Definitional unfolding of `wkdPairLoss`. -/
theorem wkdPairLoss_def (z₀ : ℝ) (pt : EuclideanSpace ℝ (Fin 2) × ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    wkdPairLoss z₀ pt v = pt.2 * (dist pt.1 v ^ 2 + z₀ ^ 2) := by
  rw [wkdPairLoss]

/-- Exact link between `wkdPairLoss` and the 3D G2U distance `guUavDist`:
`wkdPairLoss z₀ (w m, ι m) (v n) = ι m * guUavDist w v (fun _ ↦ z₀) m n ^ 2`. -/
theorem wkdPairLoss_eq_mul_sq_guUavDist (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin 2)) (m : Fin M) (n : Fin N) :
    wkdPairLoss z₀ (w m, ι m) (v n) = ι m * guUavDist w v (fun _ ↦ z₀) m n ^ 2 := by
  rw [wkdPairLoss_def, sq_guUavDist_eq_sq_dist_add_sq]

/-- Coordinate form of `wkdPairLoss`: matches `(w m 0 - v n 0)^2 + (w m 1 - v n 1)^2 + z₀^2`. -/
theorem wkdPairLoss_eq_coord_sq (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin 2)) (m : Fin M) (n : Fin N) :
    wkdPairLoss z₀ (w m, ι m) (v n) =
      ι m * ((w m 0 - v n 0) ^ 2 + (w m 1 - v n 1) ^ 2 + z₀ ^ 2) := by
  rw [wkdPairLoss_eq_mul_sq_guUavDist, sq_guUavDist]

/-- When `0 < ι m`, membership in the generalized Voronoi cell for `wkdPairLoss z₀` is equivalent
to minimizing the 3D G2U distance `guUavDist w v (fun _ ↦ z₀) m ·` (Algorithm 1, line 5). -/
theorem isInGenVoronoiCell_wkdPairLoss_iff_guUavDist_le (z₀ : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) {ι : Fin M → ℝ}
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) {m : Fin M} (hι : 0 < ι m) (n : Fin N) :
    IsInGenVoronoiCell (wkdPairLoss z₀) v n (w m, ι m) ↔
      ∀ j : Fin N, guUavDist w v (fun _ ↦ z₀) m n ≤ guUavDist w v (fun _ ↦ z₀) m j := by
  simp only [isInGenVoronoiCell_iff, wkdPairLoss_eq_mul_sq_guUavDist]
  refine forall_congr' fun j ↦ ?_
  rw [mul_le_mul_iff_right₀ hι]
  have hn : 0 ≤ guUavDist w v (fun _ ↦ z₀) m n := guUavDist_nonneg w v (fun _ ↦ z₀) m n
  have hj : 0 ≤ guUavDist w v (fun _ ↦ z₀) m j := guUavDist_nonneg w v (fun _ ↦ z₀) m j
  exact sq_le_sq₀ hn hj

/-- Nearest-UAV Voronoi cluster assignment for WKD (Algorithm 1, lines 4–5), defined
directly via `ProbabilityTheory.genVoronoiAssign`. -/
noncomputable def wkdAssign [NeZero N] (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin 2)) : Fin M → Fin N :=
  genVoronoiAssign (wkdPairLoss z₀) v ∘ fun m ↦ (w m, ι m)

/-- Definitional unfolding of `wkdAssign`. -/
theorem wkdAssign_def [NeZero N] (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    wkdAssign z₀ w ι v = genVoronoiAssign (wkdPairLoss z₀) v ∘ fun m ↦ (w m, ι m) := by
  rw [wkdAssign]

/-- `wkdAssign` produces a valid generalized Voronoi assignment for `wkdPairLoss`. -/
theorem isGenVoronoiAssignment_wkdAssign [NeZero N] (z₀ : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) (ι : Fin M → ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsGenVoronoiAssignment (wkdPairLoss z₀) v (fun m ↦ (w m, ι m)) (wkdAssign z₀ w ι v) := by
  rw [wkdAssign_def]
  exact isGenVoronoiAssignment_comp_genVoronoiAssign (wkdPairLoss z₀) v fun m ↦ (w m, ι m)

/-- Every GU `m` is assigned by `wkdAssign` to a UAV minimizing its 3D G2U distance `guUavDist`.
-/
theorem guUavDist_wkdAssign_le [NeZero N] (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    {ι : Fin M → ℝ} (hι : ∀ m, 0 < ι m) (v : Fin N → EuclideanSpace ℝ (Fin 2))
    (m : Fin M) (n : Fin N) :
    guUavDist w v (fun _ ↦ z₀) m (wkdAssign z₀ w ι v m) ≤ guUavDist w v (fun _ ↦ z₀) m n :=
  (isInGenVoronoiCell_wkdPairLoss_iff_guUavDist_le z₀ w v (hι m) _).mp
    (isGenVoronoiAssignment_wkdAssign z₀ w ι v m) n

private theorem wkdPairLoss_pt_eq_coord_sq (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (m : Fin M) (u : EuclideanSpace ℝ (Fin 2)) :
    wkdPairLoss z₀ (w m, ι m) u =
      ι m * ((w m 0 - u 0) ^ 2 + (w m 1 - u 1) ^ 2 + z₀ ^ 2) :=
  wkdPairLoss_eq_coord_sq z₀ w ι (fun _ : Fin 1 ↦ u) m 0

/-- Every `wkdSafeCentroid` is an exact generalized centroid (`IsIndexedGenCentroid`) for
`wkdPairLoss z₀` constrained to `wkdDeployBox X_min X_max Y_min Y_max`. -/
theorem isIndexedGenCentroid_wkdSafeCentroid (z₀ : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) {ι : Fin M → ℝ} (hι : ∀ m, 0 < ι m)
    {X_min X_max Y_min Y_max : ℝ}
    (hw : ∀ m, w m ∈ wkdDeployBox X_min X_max Y_min Y_max)
    {fb : EuclideanSpace ℝ (Fin 2)} (hfb : fb ∈ wkdDeployBox X_min X_max Y_min Y_max)
    (s : Finset (Fin M)) :
    IsIndexedGenCentroid (wkdPairLoss z₀) (fun m ↦ (w m, ι m))
      (wkdDeployBox X_min X_max Y_min Y_max) s (wkdSafeCentroid fb s ι w) := by
  rw [isIndexedGenCentroid_iff]
  refine ⟨wkdSafeCentroid_mem_deployBox fb s ι w X_min X_max Y_min Y_max hfb
    (fun m _ ↦ (hι m).le) (fun m _ ↦ hw m), fun v' _ ↦ ?_⟩
  rw [wkdSafeCentroid_def]
  split_ifs with hW0
  · have hs0 : s = ∅ := by
      by_contra hne
      obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < ∑ m ∈ s, ι m :=
        Finset.sum_pos' (fun m _ ↦ (hι m).le) ⟨m₀, hm₀, hι m₀⟩
      exact hpos.ne' hW0
    subst hs0; simp [indexedGenClusterLoss_apply]
  · have hWpos : 0 < ∑ m ∈ s, ι m :=
      lt_of_le_of_ne (Finset.sum_nonneg fun m _ ↦ (hι m).le) (Ne.symm hW0)
    simp only [indexedGenClusterLoss_apply]
    simp_rw [wkdPairLoss_pt_eq_coord_sq]
    exact wkdCentroid_minimizes_weightedSqDist s ι w z₀ hWpos v'

/-- One iteration of Algorithm 1 (WKD) expressed via
`ProbabilityTheory.lloydGenStep` from `PaperLib.Statistics.Clustering.GeneralizedVoronoi`. -/
noncomputable def wkdLloydStep [NeZero N] (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (v₀ : Fin N → EuclideanSpace ℝ (Fin 2))
    (state : (Fin M → Fin N) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    (Fin M → Fin N) × (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  lloydGenStep (wkdPairLoss z₀) (fun m ↦ (w m, ι m)) (fun n s ↦ wkdSafeCentroid (v₀ n) s ι w)
    state

/-- Definitional unfolding of `wkdLloydStep`. -/
theorem wkdLloydStep_def [NeZero N] (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (v₀ : Fin N → EuclideanSpace ℝ (Fin 2))
    (state : (Fin M → Fin N) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    wkdLloydStep z₀ w ι v₀ state =
      lloydGenStep (wkdPairLoss z₀) (fun m ↦ (w m, ι m))
        (fun n s ↦ wkdSafeCentroid (v₀ n) s ι w) state := by
  rw [wkdLloydStep]

/-- Global WKD weighted 3D squared distance objective `∑ m, ι_m * d_{m, assign(m)}^2`. -/
noncomputable def wkdObjective (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (assign : Fin M → Fin N) (v : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ m : Fin M, ι m * guUavDist w v (fun _ ↦ z₀) m (assign m) ^ 2

/-- Definitional unfolding of `wkdObjective`. -/
theorem wkdObjective_def (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (assign : Fin M → Fin N) (v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    wkdObjective z₀ w ι assign v =
      ∑ m : Fin M, ι m * guUavDist w v (fun _ ↦ z₀) m (assign m) ^ 2 := by
  rw [wkdObjective]

/-- Exact equality between `wkdObjective` and `ProbabilityTheory.indexedGenCVTEnergy` from
`PaperLib.Statistics.Clustering.GeneralizedVoronoi`. -/
theorem wkdObjective_eq_indexedGenCVTEnergy (z₀ : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (ι : Fin M → ℝ) (assign : Fin M → Fin N) (v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    wkdObjective z₀ w ι assign v =
      indexedGenCVTEnergy (wkdPairLoss z₀) (fun m ↦ (w m, ι m)) assign v := by
  rw [wkdObjective_def, indexedGenCVTEnergy_eq_sum_assign]
  refine Finset.sum_congr rfl fun m _ ↦ (wkdPairLoss_eq_mul_sq_guUavDist z₀ w ι v m _).symm

/-- Every iterate of Algorithm 1 (`wkdLloydStep`) preserves the UAV deployment box constraint
`IsUavInDeployBox`. -/
theorem isUavInDeployBox_wkdLloydStep_iterate [NeZero N] (z₀ : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) {ι : Fin M → ℝ} (hι : ∀ m, 0 < ι m)
    {X_min X_max Y_min Y_max : ℝ}
    (hw : ∀ m, w m ∈ wkdDeployBox X_min X_max Y_min Y_max)
    {v₀ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hv₀ : IsUavInDeployBox v₀ X_min X_max Y_min Y_max)
    (state₀ : (Fin M → Fin N) × (Fin N → EuclideanSpace ℝ (Fin 2)))
    (hinit : IsUavInDeployBox state₀.2 X_min X_max Y_min Y_max) (t : ℕ) :
    IsUavInDeployBox ((wkdLloydStep z₀ w ι v₀)^[t] state₀).2 X_min X_max Y_min Y_max := by
  rw [isUavInDeployBox_iff_forall_mem] at hv₀ hinit ⊢
  induction t with
  | zero => exact hinit
  | succ t _ =>
      intro n
      rw [Function.iterate_succ_apply', wkdLloydStep_def, lloydGenStep_snd]
      exact wkdSafeCentroid_mem_deployBox (v₀ n) _ ι w X_min X_max Y_min Y_max (hv₀ n)
        (fun m _ ↦ (hι m).le) (fun m _ ↦ hw m)

/-- Monotone descent of the WKD objective along Algorithm 1 iterations
(`antitone_indexedGenCVTEnergy_iterate`). -/
theorem antitone_wkdObjective_iterate [NeZero N] (z₀ : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) {ι : Fin M → ℝ} (hι : ∀ m, 0 < ι m)
    {X_min X_max Y_min Y_max : ℝ}
    (hw : ∀ m, w m ∈ wkdDeployBox X_min X_max Y_min Y_max)
    {v₀ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hv₀ : IsUavInDeployBox v₀ X_min X_max Y_min Y_max)
    (state₀ : (Fin M → Fin N) × (Fin N → EuclideanSpace ℝ (Fin 2)))
    (hinit : IsUavInDeployBox state₀.2 X_min X_max Y_min Y_max) :
    Antitone fun t : ℕ ↦
      wkdObjective z₀ w ι ((wkdLloydStep z₀ w ι v₀)^[t] state₀).1
        ((wkdLloydStep z₀ w ι v₀)^[t] state₀).2 := by
  have hstep_eq : wkdLloydStep z₀ w ι v₀ =
      lloydGenStep (wkdPairLoss z₀) (fun m ↦ (w m, ι m))
        (fun n s ↦ wkdSafeCentroid (v₀ n) s ι w) :=
    funext fun s ↦ wkdLloydStep_def z₀ w ι v₀ s
  simp only [wkdObjective_eq_indexedGenCVTEnergy, hstep_eq]
  rw [isUavInDeployBox_iff_forall_mem] at hv₀ hinit
  exact antitone_indexedGenCVTEnergy_iterate hinit fun n s ↦
    isIndexedGenCentroid_wkdSafeCentroid z₀ w hι hw (hv₀ n) s

/-- Finite stabilization of Algorithm 1 (WKD): from any box-admissible
initial state, iterating `wkdLloydStep` reaches in finitely many steps an exact fixed point
`IsGenCVTStopped` satisfying `IsIndexedGenCVT` (simultaneously optimal nearest-UAV Voronoi
assignment and box-constrained weighted centroids). -/
theorem exists_isGenCVTStopped_wkdLloydStep [NeZero N] (z₀ : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 2)) {ι : Fin M → ℝ} (hι : ∀ m, 0 < ι m)
    {X_min X_max Y_min Y_max : ℝ}
    (hw : ∀ m, w m ∈ wkdDeployBox X_min X_max Y_min Y_max)
    {v₀ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hv₀ : IsUavInDeployBox v₀ X_min X_max Y_min Y_max)
    (state₀ : (Fin M → Fin N) × (Fin N → EuclideanSpace ℝ (Fin 2)))
    (hinit : IsUavInDeployBox state₀.2 X_min X_max Y_min Y_max) :
    ∃ t : ℕ,
      IsGenCVTStopped (wkdPairLoss z₀) (fun m ↦ (w m, ι m))
        (fun n s ↦ wkdSafeCentroid (v₀ n) s ι w) ((wkdLloydStep z₀ w ι v₀)^[t] state₀) ∧
      IsIndexedGenCVT (wkdPairLoss z₀) (fun m ↦ (w m, ι m))
        (fun _ ↦ wkdDeployBox X_min X_max Y_min Y_max)
        ((wkdLloydStep z₀ w ι v₀)^[t] state₀).1 ((wkdLloydStep z₀ w ι v₀)^[t] state₀).2 := by
  let loss := wkdPairLoss z₀
  let u : Fin M → EuclideanSpace ℝ (Fin 2) × ℝ := fun m ↦ (w m, ι m)
  let φ : Fin N → Finset (Fin M) → EuclideanSpace ℝ (Fin 2) :=
    fun n s ↦ wkdSafeCentroid (v₀ n) s ι w
  let step := lloydGenStep loss u φ
  have hstep_eq : wkdLloydStep z₀ w ι v₀ = step := funext fun s ↦ wkdLloydStep_def z₀ w ι v₀ s
  rw [isUavInDeployBox_iff_forall_mem] at hv₀ hinit
  have hcent : ∀ (n : Fin N) (s : Finset (Fin M)),
      IsIndexedGenCentroid loss u (wkdDeployBox X_min X_max Y_min Y_max) s (φ n s) :=
    fun n s ↦ isIndexedGenCentroid_wkdSafeCentroid z₀ w hι hw (hv₀ n) s
  have hant : Antitone fun t : ℕ ↦
      indexedGenCVTEnergy loss u (step^[t] state₀).1 (step^[t] state₀).2 :=
    antitone_indexedGenCVTEnergy_iterate hinit hcent
  obtain ⟨k₁, k₂, hne, heq_c⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun t : ℕ ↦ (step^[t + 1] state₀).1)
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm heq_c.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let a := k₁ + 1
  let b := k₂ + 1
  have hab : a < b := Nat.succ_lt_succ hlt
  have hstep_snd : ∀ t : ℕ, (step^[t + 1] state₀).2 =
      fun n ↦ φ n (clusterFiber (step^[t + 1] state₀).1 n) := fun t ↦ by
    ext n; rw [Function.iterate_succ_apply', lloydGenStep_snd, lloydGenStep_fst]
  have heq_state : step^[a] state₀ = step^[b] state₀ := by
    apply Prod.ext heq_c
    rw [hstep_snd k₁, hstep_snd k₂, heq_c]
  have henergy_eq :
      indexedGenCVTEnergy loss u (step^[a] state₀).1 (step^[a] state₀).2 =
        indexedGenCVTEnergy loss u (step^[b] state₀).1 (step^[b] state₀).2 := by
    rw [heq_state]
  have hassign_ant : ∀ s : ℕ, a ≤ s → s < b →
      ∀ m : Fin M, (step^[s + 1] state₀).1 m ≤ (step^[s] state₀).1 m := by
    intro s hsa hsb m
    have hs_eq :
        indexedGenCVTEnergy loss u (step^[s + 1] state₀).1 (step^[s + 1] state₀).2 =
          indexedGenCVTEnergy loss u (step^[s] state₀).1 (step^[s] state₀).2 := by
      have h1 := hant (Nat.le_succ s)
      have h2 := hant hsa
      have h3 := hant (Nat.succ_le_of_lt hsb)
      linarith [henergy_eq]
    have hadm : ∀ n : Fin N, (step^[s] state₀).2 n ∈ wkdDeployBox X_min X_max Y_min Y_max := by
      intro n
      have hsub := isUavInDeployBox_wkdLloydStep_iterate z₀ w hι hw
        ((isUavInDeployBox_iff_forall_mem v₀ _ _ _ _).mpr hv₀) state₀
        ((isUavInDeployBox_iff_forall_mem state₀.2 _ _ _ _).mpr hinit) s
      rw [hstep_eq] at hsub
      exact (isUavInDeployBox_iff_forall_mem _ _ _ _ _).mp hsub n
    have hcent_le :
        indexedGenCVTEnergy loss u (step^[s + 1] state₀).1 (step^[s + 1] state₀).2 ≤
          indexedGenCVTEnergy loss u (step^[s + 1] state₀).1 (step^[s] state₀).2 := by
      rw [Function.iterate_succ_apply']
      refine indexedGenCVTEnergy_centroid_le hadm fun n ↦ ?_
      rw [lloydGenStep_snd]
      exact hcent n _
    have hvor_le :
        indexedGenCVTEnergy loss u (step^[s + 1] state₀).1 (step^[s] state₀).2 ≤
          indexedGenCVTEnergy loss u (step^[s] state₀).1 (step^[s] state₀).2 := by
      refine indexedGenCVTEnergy_voronoi_le ?_
      rw [Function.iterate_succ_apply', lloydGenStep_fst]
      exact isGenVoronoiAssignment_comp_genVoronoiAssign loss (step^[s] state₀).2 u
    have hvor_eq :
        indexedGenCVTEnergy loss u (step^[s + 1] state₀).1 (step^[s] state₀).2 =
          indexedGenCVTEnergy loss u (step^[s] state₀).1 (step^[s] state₀).2 := by
      linarith
    simp only [indexedGenCVTEnergy_eq_sum_assign] at hvor_eq
    have hpt_le : ∀ j : Fin M,
        loss (u j) ((step^[s] state₀).2 ((step^[s + 1] state₀).1 j)) ≤
          loss (u j) ((step^[s] state₀).2 ((step^[s] state₀).1 j)) := fun j ↦ by
      rw [Function.iterate_succ_apply', lloydGenStep_fst]
      exact isGenVoronoiAssignment_comp_genVoronoiAssign loss (step^[s] state₀).2 u j _
    have hpt_eq : loss (u m) ((step^[s] state₀).2 ((step^[s + 1] state₀).1 m)) =
        loss (u m) ((step^[s] state₀).2 ((step^[s] state₀).1 m)) := by
      have hsub_nn : ∀ j ∈ (Finset.univ : Finset (Fin M)),
          0 ≤ loss (u j) ((step^[s] state₀).2 ((step^[s] state₀).1 j)) -
            loss (u j) ((step^[s] state₀).2 ((step^[s + 1] state₀).1 j)) :=
        fun j _ ↦ sub_nonneg.mpr (hpt_le j)
      have hsum0 : (∑ j : Fin M, (loss (u j) ((step^[s] state₀).2 ((step^[s] state₀).1 j)) -
          loss (u j) ((step^[s] state₀).2 ((step^[s + 1] state₀).1 j)))) = 0 := by
        rw [Finset.sum_sub_distrib, hvor_eq, sub_self]
      have hm0 := (Finset.sum_eq_zero_iff_of_nonneg hsub_nn).mp hsum0 m (Finset.mem_univ m)
      linarith
    have hcell : IsInGenVoronoiCell loss (step^[s] state₀).2 ((step^[s] state₀).1 m) (u m) := by
      intro j
      rw [← hpt_eq, Function.iterate_succ_apply', lloydGenStep_fst]
      exact isGenVoronoiAssignment_comp_genVoronoiAssign loss (step^[s] state₀).2 u m j
    rw [Function.iterate_succ_apply', lloydGenStep_fst]
    exact genVoronoiAssign_le_of_isInGenVoronoiCell loss (step^[s] state₀).2 hcell
  have hc_a_eq_b : ∀ m : Fin M, (step^[a + 1] state₀).1 m = (step^[a] state₀).1 m := by
    intro m
    have htele : ∀ t : ℕ, (a + 1) + t ≤ b →
        (step^[(a + 1) + t] state₀).1 m ≤ (step^[a + 1] state₀).1 m := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
          have h1 := hassign_ant ((a + 1) + t) (by omega) ht m
          exact h1.trans (ih (Nat.le_of_lt ht))
    have h2 : (step^[b] state₀).1 m ≤ (step^[a + 1] state₀).1 m := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
      have hb_eq : b = (a + 1) + d := hd
      rw [hb_eq]
      exact htele d (by omega)
    have h1 := hassign_ant a le_rfl hab m
    have heq_ab : (step^[b] state₀).1 m = (step^[a] state₀).1 m := congrFun heq_c.symm m
    omega
  have hstop : IsGenCVTStopped loss u φ (step^[a] state₀) := by
    rw [isGenCVTStopped_iff]
    change step (step^[a] state₀) = step^[a] state₀
    have hc1 : (step^[a + 1] state₀).1 = (step^[a] state₀).1 := funext hc_a_eq_b
    rw [← Function.iterate_succ_apply' step a state₀]
    apply Prod.ext hc1
    rw [show a + 1 = (k₁ + 1) + 1 from rfl, hstep_snd (k₁ + 1),
      show (step^[(k₁ + 1) + 1] state₀).1 = (step^[k₁ + 1] state₀).1 from hc1]
    exact (hstep_snd k₁).symm
  refine ⟨a, ?_, ?_⟩
  · rwa [hstep_eq]
  · rw [hstep_eq]
    exact isIndexedGenCVT_of_isGenCVTStopped hstop hcent

/-- GU-to-UAV connection matrix `\delta_m^n` produced by Algorithm 1 (line 12) from a cluster
assignment `assign : Fin M → Fin N`. -/
def wkdConnectionMatrix (assign : Fin M → Fin N) (m : Fin M) (n : Fin N) : ℝ :=
  if n = assign m then 1 else 0

/-- Definitional unfolding of `wkdConnectionMatrix`. -/
theorem wkdConnectionMatrix_def (assign : Fin M → Fin N) (m : Fin M) (n : Fin N) :
    wkdConnectionMatrix assign m n = if n = assign m then 1 else 0 := by
  rw [wkdConnectionMatrix]

/-- Cluster fiber equivalence: `wkdConnectionMatrix assign m n = 1` iff `m` belongs to the
canonical `ProbabilityTheory.clusterFiber assign n`. -/
theorem wkdConnectionMatrix_eq_one_iff_mem_clusterFiber (assign : Fin M → Fin N) (m : Fin M)
    (n : Fin N) :
    wkdConnectionMatrix assign m n = 1 ↔ m ∈ clusterFiber assign n := by
  rw [wkdConnectionMatrix_def, mem_clusterFiber_iff]
  split_ifs with h
  · simp [h.symm]
  · simp [Ne.symm h]

/-- Canonical `ProbabilityTheory.IsClusterPartition` induced by `assign : Fin M → Fin N` over
`Finset.univ` (`clusterFiber`). -/
theorem isClusterPartition_clusterFiber_wkdAssign (assign : Fin M → Fin N) :
    IsClusterPartition (Finset.univ : Finset (Fin M)) (Finset.univ : Finset (Fin N))
      (clusterFiber assign) :=
  isClusterPartition_clusterFiber assign

/-- The connection matrix produced by Algorithm 1 is always binary. -/
theorem isBinaryMatrix_wkdConnectionMatrix (assign : Fin M → Fin N) :
    IsBinaryMatrix (wkdConnectionMatrix assign) := by
  rw [isBinaryMatrix_iff]
  intro m n
  rw [wkdConnectionMatrix_def]
  split_ifs <;> [right; left] <;> rfl

/-- The connection matrix produced by Algorithm 1 always satisfies the
single-UAV access constraint `∑ n, δ_m^n = 1`. -/
theorem isSingleUavAssigned_wkdConnectionMatrix (assign : Fin M → Fin N) :
    IsSingleUavAssigned (wkdConnectionMatrix assign) := by
  rw [isSingleUavAssigned_iff]
  intro m
  simp [wkdConnectionMatrix_def]

end WeightedKMeansDeployment

end Papers.arxiv_2506_01972
