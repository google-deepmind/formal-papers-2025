module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "Bounding User Contributions for User-Level Differentially Private Mean Estimation",
   arXiv:2502.04749 (v5), https://arxiv.org/abs/2502.04749v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04749.Experiments

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adapted AKMV Comparison Mechanism and User-Average Pre-Processing (Section IV)

This module formalizes the user-level adapted AKMV comparison mechanism and user-average
pre-processing analysis of Section IV (`experiments.tex:2, 78-94`) of V. Arvind Rameshwar and
Anshoo Tandon, *Bounding User Contributions for User-Level Differentially Private Mean Estimation*
(`arXiv:2502.04749v5`):

1. **Adapted AKMV mechanism** (`experiments.tex:2, 78-83`):
   - per-user sample sum (`userSum`), scalar clipped AKMV estimator (`akmvEstimator`), and
     Laplace release mechanism (`akmvMechanism`);
   - exact user-level sensitivity $\min\{T, U m^\star\} / \sum m_\ell$
     (`userLevelSensitivity_akmvEstimator`), $\varepsilon / 2$-DP guarantee for the release step
     (`isUserLevelDP_akmvMechanism`), exact worst-case bias (`biasError_akmvEstimator`), and
     exact worst-case error (`akmvWorstCaseError`).
2. **User-average pre-processing** (`experiments.tex:92-94`):
   - replacing every sample of user $\ell$ by user $\ell$'s sample mean (`userAvgDataset`);
   - convexity preservation of validity (`userAvgDataset_mem_validDataset`), invariance of
     `sampleMean` (`sampleMean_userAvgDataset`), simplified representation under user-level
     clipping thresholds (`clippedMeanEstimator_userAvgDataset_eq`), and exact preservation of
     worst-case error (`worstCaseError_userAvg_clippedMeanEstimator_dim_one`,
     `worstCaseError_userAvg_clippedMeanEstimator_of_two_le`).

## Main declarations

- `Papers.arxiv_2502_04749.userSum`, `Papers.arxiv_2502_04749.akmvEstimator`,
  `Papers.arxiv_2502_04749.userLevelSensitivity_akmvEstimator`,
  `Papers.arxiv_2502_04749.akmvMechanism`,
  `Papers.arxiv_2502_04749.isUserLevelDP_akmvMechanism`,
  `Papers.arxiv_2502_04749.biasError_akmvEstimator`,
  `Papers.arxiv_2502_04749.akmvWorstCaseError`
- `Papers.arxiv_2502_04749.userAvgDataset`,
  `Papers.arxiv_2502_04749.userAvgDataset_mem_validDataset`,
  `Papers.arxiv_2502_04749.sampleMean_userAvgDataset`,
  `Papers.arxiv_2502_04749.clippedMeanEstimator_userAvgDataset_eq`,
  `Papers.arxiv_2502_04749.worstCaseError_userAvg_clippedMeanEstimator_dim_one`,
  `Papers.arxiv_2502_04749.worstCaseError_userAvg_clippedMeanEstimator_of_two_le`

## Source correspondence

- `experiments.tex:2, 78-83`: `userSum`, `akmvEstimator`, `akmvMechanism`,
  `userLevelSensitivity_akmvEstimator`, `isUserLevelDP_akmvMechanism`, `biasError_akmvEstimator`,
  `akmvWorstCaseError`.
- `experiments.tex:92-94`: `userAvgDataset`, `userAvgDataset_mem_validDataset`,
  `sampleMean_userAvgDataset`, `clippedMeanEstimator_userAvgDataset_eq`,
  `worstCaseError_userAvg_clippedMeanEstimator_dim_one`,
  `worstCaseError_userAvg_clippedMeanEstimator_of_two_le`.

## Formalization Notes

None in Section IV.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_04749

/-! ### Comparison mechanism 2: Adapted AKMV mechanism -/

/-- Sum $\sigma^{(\ell)} = \sum_{j=1}^{m_\ell} \mathbf{x}_j^{(\ell)}$ of the samples contributed
by user $\ell$ (`experiments.tex:2`). -/
def userSum {L d : ℕ} {m : Fin L → ℕ} (D : Dataset L d m) (l : Fin L) : Fin d → ℝ :=
  ∑ j : Fin (m l), D l j

/-- Unfolding formula for `userSum`. -/
lemma userSum_def {L d : ℕ} {m : Fin L → ℕ} (D : Dataset L d m) (l : Fin L) :
    userSum D l = ∑ j : Fin (m l), D l j := by
  unfold userSum; rfl

/-- Coordinatewise evaluation of `userSum`. -/
@[simp]
lemma userSum_apply {L d : ℕ} {m : Fin L → ℕ} (D : Dataset L d m) (l : Fin L) (i : Fin d) :
    userSum D l i = ∑ j : Fin (m l), D l j i := by
  simp [userSum_def]

/-- AKMV scalar clipped estimator $\widehat{f}_T(\mathcal{D}) =
\frac{1}{\sum_{\ell'} m_{\ell'}} \sum_{\ell=1}^L \Pi_{[0, T]}(\sigma^{(\ell)})$
(`experiments.tex:79`). -/
noncomputable def akmvEstimator {L : ℕ} {m : Fin L → ℕ} (T : ℝ) (D : Dataset L 1 m) :
    Fin 1 → ℝ :=
  fun _ ↦ (∑ l : Fin L, intervalProj 0 T (userSum D l 0)) / (totalSamples m : ℝ)

/-- Unfolding formula for `akmvEstimator`. -/
lemma akmvEstimator_def {L : ℕ} {m : Fin L → ℕ} (T : ℝ) (D : Dataset L 1 m) :
    akmvEstimator T D =
      fun _ ↦ (∑ l : Fin L, intervalProj 0 T (userSum D l 0)) / (totalSamples m : ℝ) := by
  unfold akmvEstimator; rfl

/-- Coordinate evaluation of `akmvEstimator`. -/
@[simp]
lemma akmvEstimator_apply {L : ℕ} {m : Fin L → ℕ} (T : ℝ) (D : Dataset L 1 m) (i : Fin 1) :
    akmvEstimator T D i =
      (∑ l : Fin L, intervalProj 0 T (userSum D l 0)) / (totalSamples m : ℝ) := by
  rw [akmvEstimator_def]

private lemma userSum_mem_Icc {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : Dataset L 1 m}
    (hD : D ∈ ValidDataset L 1 m U) (l : Fin L) :
    userSum D l 0 ∈ Icc 0 (U * (m l : ℝ)) := by
  rw [mem_validDataset_iff] at hD
  rw [mem_Icc, userSum_apply]
  have hcoord : ∀ j : Fin (m l), 0 ≤ D l j 0 ∧ D l j 0 ≤ U := by
    intro j
    have hx := hD l j
    exact ⟨simplex_nonneg hx 0, by simpa [Fin.sum_univ_one] using simplex_sum_le hx⟩
  refine ⟨Finset.sum_nonneg fun j _ ↦ (hcoord j).1, ?_⟩
  calc
    ∑ j : Fin (m l), D l j 0 ≤ ∑ _ : Fin (m l), U :=
      Finset.sum_le_sum fun j _ ↦ (hcoord j).2
    _ = U * (m l : ℝ) := by simp [mul_comm]

private lemma l1Norm_akmvEstimator_sub_le {L : ℕ} {m : Fin L → ℕ} {U T : ℝ}
    (hU : 0 ≤ U) (hT : 0 ≤ T) {D₁ D₂ : Dataset L 1 m} (hD₁ : D₁ ∈ ValidDataset L 1 m U)
    (hD₂ : D₂ ∈ ValidDataset L 1 m U) (hNbr : UserLevelNeighbours D₁ D₂) :
    l1Norm (akmvEstimator T D₁ - akmvEstimator T D₂) ≤
      min T (U * (maxContrib m : ℝ)) / (totalSamples m : ℝ) := by
  rw [userLevelNeighbours_def] at hNbr
  rcases hNbr with ⟨l₀, _, hEq⟩
  have hsub : akmvEstimator T D₁ 0 - akmvEstimator T D₂ 0 =
      (intervalProj 0 T (userSum D₁ l₀ 0) - intervalProj 0 T (userSum D₂ l₀ 0)) /
        (totalSamples m : ℝ) := by
    simp only [akmvEstimator_apply, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single l₀]
    · intro l _ hl
      rw [userSum_def, userSum_def, hEq l hl, sub_self]
    · simp
  have hbound : ∀ D ∈ ValidDataset L 1 m U,
      intervalProj 0 T (userSum D l₀ 0) ∈ Icc 0 (min T (U * (maxContrib m : ℝ))) := by
    intro D hD
    have hs := userSum_mem_Icc hD l₀
    have hle_m : (m l₀ : ℝ) ≤ (maxContrib m : ℝ) := Nat.cast_le.mpr (le_maxContrib m l₀)
    have hs_max : userSum D l₀ 0 ≤ U * (maxContrib m : ℝ) :=
      hs.2.trans (mul_le_mul_of_nonneg_left hle_m hU)
    have hproj_le_s : intervalProj 0 T (userSum D l₀ 0) ≤ userSum D l₀ 0 := by
      rw [intervalProj_def, max_eq_left hs.1]
      exact min_le_left _ _
    exact ⟨le_intervalProj hT _, le_min (intervalProj_le 0 T _) (hproj_le_s.trans hs_max)⟩
  have h1 := hbound D₁ hD₁
  have h2 := hbound D₂ hD₂
  rw [l1Norm_def, Fin.sum_univ_one, Pi.sub_apply, hsub, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (totalSamples m) : (0 : ℝ) ≤ _)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (totalSamples m))
  rw [abs_le]
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

private lemma bddAbove_sensitivity_akmvEstimator {L : ℕ} {m : Fin L → ℕ} {U T : ℝ}
    (hU : 0 ≤ U) (hT : 0 ≤ T) :
    BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L 1 m U, ∃ D₂ ∈ ValidDataset L 1 m U,
      UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (akmvEstimator T D₁ - akmvEstimator T D₂)} := by
  refine ⟨min T (U * (maxContrib m : ℝ)) / (totalSamples m : ℝ), ?_⟩
  rintro _ ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
  exact l1Norm_akmvEstimator_sub_le hU hT hD₁ hD₂ hNbr

/-- Exact user-level sensitivity of the AKMV estimator `akmvEstimator T`:
$\Delta_{\widehat{g}_T} = \frac{\min\{T, U m^\star\}}{\sum_{\ell'} m_{\ell'}}$. -/
theorem userLevelSensitivity_akmvEstimator {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U T : ℝ} (hU : 0 < U) (hT : 0 ≤ T) :
    userLevelSensitivity U (akmvEstimator (L := L) (m := m) T) =
      min T (U * (maxContrib m : ℝ)) / (totalSamples m : ℝ) := by
  classical
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty m
  have hmax : maxContrib m = m l₀ := by
    rw [maxContrib_def]
    apply le_antisymm
    · exact Finset.sup_le fun l _ ↦ hl₀ ▸ Finset.le_sup' m (Finset.mem_univ l)
    · exact Finset.le_sup (Finset.mem_univ l₀)
  let D₁ : Dataset L 1 m := 0
  let u : Fin (m l₀) → (Fin 1 → ℝ) := fun _ _ ↦ U
  let D₂ : Dataset L 1 m := Function.update D₁ l₀ u
  have hne : D₁ l₀ ≠ u := by
    intro hEq
    have h0 : D₁ l₀ ⟨0, hm l₀⟩ 0 = u ⟨0, hm l₀⟩ 0 := by rw [hEq]
    change (0 : ℝ) = U at h0
    linarith
  have hD₁ : D₁ ∈ ValidDataset L 1 m U := zero_mem_validDataset hU.le
  have hD₂ : D₂ ∈ ValidDataset L 1 m U := by
    rw [mem_validDataset_iff]
    intro l j
    dsimp only [D₂]
    by_cases hl : l = l₀
    · subst hl
      rw [Function.update_self]
      exact mem_simplex_mk (fun _ ↦ hU.le) (by simp [u])
    · rw [Function.update_of_ne hl]
      exact zero_mem_simplex hU.le
  have hNbr : UserLevelNeighbours D₁ D₂ := userLevelNeighbours_update D₁ l₀ u hne
  apply le_antisymm
  · rw [userLevelSensitivity_def]
    refine csSup_le ⟨_, D₁, hD₁, D₂, hD₂, hNbr, rfl⟩ ?_
    rintro _ ⟨D₁', hD₁', D₂', hD₂', hNbr', rfl⟩
    exact l1Norm_akmvEstimator_sub_le hU.le hT hD₁' hD₂' hNbr'
  · have hval :
        l1Norm (akmvEstimator T D₁ - akmvEstimator T D₂) =
          min T (U * (maxContrib m : ℝ)) / (totalSamples m : ℝ) := by
      have hsub : akmvEstimator T D₁ 0 - akmvEstimator T D₂ 0 =
          (intervalProj 0 T (userSum D₁ l₀ 0) - intervalProj 0 T (userSum D₂ l₀ 0)) /
            (totalSamples m : ℝ) := by
        simp only [akmvEstimator_apply, ← sub_div, ← Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single l₀]
        · intro l _ hl
          dsimp only [D₂]
          rw [userSum_def, userSum_def, Function.update_of_ne hl, sub_self]
        · simp
      have hs1 : userSum D₁ l₀ 0 = 0 := by simp [userSum_apply, D₁]
      have hs2 : userSum D₂ l₀ 0 = U * (maxContrib m : ℝ) := by
        dsimp only [D₂]
        rw [userSum_apply, Function.update_self, hmax]
        simp [u, mul_comm]
      have hmax_nonneg : 0 ≤ U * (maxContrib m : ℝ) :=
        mul_nonneg hU.le (Nat.cast_nonneg _)
      rw [l1Norm_def, Fin.sum_univ_one, Pi.sub_apply, hsub, hs1, hs2,
        intervalProj_of_le_left hT le_rfl, zero_sub, abs_div, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (totalSamples m) : (0 : ℝ) ≤ _)]
      have hproj2 : intervalProj 0 T (U * (maxContrib m : ℝ)) =
          min T (U * (maxContrib m : ℝ)) := by
        rw [intervalProj_def, max_eq_left hmax_nonneg, min_comm]
      rw [hproj2, abs_of_nonneg (le_min hT hmax_nonneg)]
    rw [← hval, userLevelSensitivity_def]
    exact le_csSup (bddAbove_sensitivity_akmvEstimator hU.le hT)
      ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩

/-- When $0 \le T \le U m^\star$, the user-level sensitivity of `akmvEstimator T` equals
$\frac{T}{\sum_{\ell'} m_{\ell'}}$. -/
theorem userLevelSensitivity_akmvEstimator_of_le {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U T : ℝ} (hU : 0 < U) (hT : 0 ≤ T)
    (hTU : T ≤ U * (maxContrib m : ℝ)) :
    userLevelSensitivity U (akmvEstimator (L := L) (m := m) T) = T / (totalSamples m : ℝ) := by
  rw [userLevelSensitivity_akmvEstimator hm hU hT, min_eq_left hTU]

/-- The AKMV release mechanism $M_{\mathrm{AKMV}}(\mathcal{D}) = \widehat{f}_T(\mathcal{D}) +
\mathbf{Z}_3$ with $\mathbf{Z}_3 \sim \mathrm{Lap}(2\Delta_{\widehat{g}_T} / \varepsilon)$,
corresponding to privacy budget $\varepsilon / 2$ for the release step (`experiments.tex:79`). -/
noncomputable def akmvMechanism {L : ℕ} {m : Fin L → ℕ} (U ε T : ℝ) (D : Dataset L 1 m) :
    Measure (Fin 1 → ℝ) :=
  laplaceDPMechanism U (ε / 2) (akmvEstimator T) D

/-- Unfolding formula for `akmvMechanism`. -/
lemma akmvMechanism_def {L : ℕ} {m : Fin L → ℕ} (U ε T : ℝ) (D : Dataset L 1 m) :
    akmvMechanism U ε T D = laplaceDPMechanism U (ε / 2) (akmvEstimator T) D := by
  unfold akmvMechanism; rfl

/-- Explicit vector Laplace presentation of `akmvMechanism` with scale
$2\Delta_{\widehat{g}_T} / \varepsilon$. -/
lemma akmvMechanism_eq_laplaceVecMeasure {L : ℕ} {m : Fin L → ℕ} (U ε T : ℝ)
    (D : Dataset L 1 m) :
    akmvMechanism U ε T D =
      laplaceVecMeasure (akmvEstimator T D)
        (2 * userLevelSensitivity U (akmvEstimator (L := L) (m := m) T) / ε) := by
  rw [akmvMechanism_def, laplaceDPMechanism_def, div_div_eq_mul_div, mul_comm _ 2]

/-- Explicit product Laplace presentation of `akmvMechanism` when $T > 0$, $U > 0$,
$\varepsilon > 0$, and $m_\ell > 0$. -/
lemma akmvMechanism_eq_laplacePiMeasure {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε T : ℝ} (hU : 0 < U) (hε : 0 < ε) (hT : 0 < T)
    (D : Dataset L 1 m) :
    akmvMechanism U ε T D =
      InformationTheory.laplacePiMeasure (akmvEstimator T D)
        (2 * userLevelSensitivity U (akmvEstimator (L := L) (m := m) T) / ε) := by
  have hm0 : 0 < maxContrib m := lt_of_lt_of_le (hm 0) (le_maxContrib m 0)
  have hΔ : 0 < userLevelSensitivity U (akmvEstimator (L := L) (m := m) T) := by
    rw [userLevelSensitivity_akmvEstimator hm hU hT.le]
    exact div_pos (lt_min hT (mul_pos hU (Nat.cast_pos.mpr hm0)))
      (Nat.cast_pos.mpr (totalSamples_pos hm))
  rw [akmvMechanism_eq_laplaceVecMeasure,
    laplaceVecMeasure_of_pos _ (div_pos (mul_pos (by norm_num) hΔ) hε)]

/-- `akmvMechanism U ε T D` is always a probability measure on $\mathbb{R}^1$. -/
theorem isProbabilityMeasure_akmvMechanism {L : ℕ} {m : Fin L → ℕ} (U ε T : ℝ)
    (D : Dataset L 1 m) :
    IsProbabilityMeasure (akmvMechanism U ε T D) :=
  isProbabilityMeasure_laplaceDPMechanism U (ε / 2) (akmvEstimator T) D

/-- For $T \ge 0$, $U \ge 0$, and $\varepsilon > 0$, `akmvMechanism` is user-level
$(\varepsilon / 2)$-differentially private (with respect to the release step at fixed threshold
$T$). -/
theorem isUserLevelDP_akmvMechanism {L : ℕ} {m : Fin L → ℕ} {U ε T : ℝ}
    (hU : 0 ≤ U) (hε : 0 < ε) (hT : 0 ≤ T) :
    IsUserLevelDP U (akmvMechanism (L := L) (m := m) U ε T) (ε / 2) := by
  rw [show akmvMechanism U ε T = laplaceDPMechanism U (ε / 2) (akmvEstimator T) from
    funext fun D ↦ akmvMechanism_def U ε T D]
  exact isUserLevelDP_laplaceDPMechanism (bddAbove_sensitivity_akmvEstimator hU hT) (half_pos hε)

/-- Exact worst-case bias error of `akmvEstimator T` on `ValidDataset L 1 m U`:
$\beta^{(1)}(\widehat{f}_T) = \frac{1}{\sum_{\ell'} m_{\ell'}}
\sum_{\ell=1}^L \max\{U m_\ell - T, 0\}$. -/
theorem biasError_akmvEstimator {L : ℕ} {m : Fin L → ℕ} {U T : ℝ} (hU : 0 ≤ U) :
    biasError U (akmvEstimator (L := L) (m := m) T) =
      (∑ l : Fin L, max (U * (m l : ℝ) - T) 0) / (totalSamples m : ℝ) := by
  have hpoint : ∀ D ∈ ValidDataset L 1 m U,
      l1Norm (sampleMean m D - akmvEstimator T D) =
        (∑ l : Fin L, max (userSum D l 0 - T) 0) / (totalSamples m : ℝ) := by
    intro D hD
    have hdiff : sampleMean m D 0 - akmvEstimator T D 0 =
        (∑ l : Fin L, (userSum D l 0 - intervalProj 0 T (userSum D l 0))) /
          (totalSamples m : ℝ) := by
      simp only [sampleMean_apply, akmvEstimator_apply, userSum_apply, ← sub_div,
        ← Finset.sum_sub_distrib]
    have hterm : ∀ l : Fin L,
        userSum D l 0 - intervalProj 0 T (userSum D l 0) = max (userSum D l 0 - T) 0 := by
      intro l
      have hs := userSum_mem_Icc hD l
      rw [intervalProj_def, max_eq_left hs.1]
      rcases le_total (userSum D l 0) T with hle | hge
      · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
      · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]
    have hsum_nonneg :
        0 ≤ ∑ l : Fin L, (userSum D l 0 - intervalProj 0 T (userSum D l 0)) := by
      refine Finset.sum_nonneg fun l _ ↦ ?_
      rw [hterm l]
      exact le_max_right _ _
    rw [l1Norm_def, Fin.sum_univ_one, Pi.sub_apply, hdiff, abs_div, abs_of_nonneg hsum_nonneg,
      abs_of_nonneg (Nat.cast_nonneg (totalSamples m))]
    simp_rw [hterm]
  have hupper : ∀ D ∈ ValidDataset L 1 m U,
      l1Norm (sampleMean m D - akmvEstimator T D) ≤
        (∑ l : Fin L, max (U * (m l : ℝ) - T) 0) / (totalSamples m : ℝ) := by
    intro D hD
    rw [hpoint D hD]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (totalSamples m))
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hs := userSum_mem_Icc hD l
    exact max_le_max_right 0 (sub_le_sub_right hs.2 T)
  have hBdd :
      BddAbove ((fun D ↦ l1Norm (sampleMean m D - akmvEstimator T D)) ''
        ValidDataset L 1 m U) := by
    refine ⟨(∑ l : Fin L, max (U * (m l : ℝ) - T) 0) / (totalSamples m : ℝ), ?_⟩
    rintro _ ⟨D, hD, rfl⟩
    exact hupper D hD
  apply le_antisymm
  · rw [biasError_def]
    refine csSup_le (Set.Nonempty.image _ (validDataset_nonempty hU)) ?_
    rintro _ ⟨D, hD, rfl⟩
    exact hupper D hD
  · let DU : Dataset L 1 m := fun _ _ _ ↦ U
    have hDU : DU ∈ ValidDataset L 1 m U :=
      mem_validDataset_iff.mpr fun _ _ ↦ mem_simplex_mk (fun _ ↦ hU) (by simp [DU])
    have hval :
        l1Norm (sampleMean m DU - akmvEstimator T DU) =
          (∑ l : Fin L, max (U * (m l : ℝ) - T) 0) / (totalSamples m : ℝ) := by
      rw [hpoint DU hDU]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hs : userSum DU l 0 = U * (m l : ℝ) := by simp [userSum_apply, DU, mul_comm]
      rw [hs]
    rw [← hval, biasError_def]
    exact le_csSup hBdd ⟨DU, hDU, rfl⟩

/-- Exact worst-case error of the AKMV release mechanism (with budget $\varepsilon / 2$ for
the additive Laplace release at fixed threshold $T \ge 0$):
$E_{\mathrm{AKMV}}(T) = \frac{1}{\sum_{\ell'} m_{\ell'}} \sum_{\ell=1}^L \max\{U m_\ell - T, 0\} +
\frac{2 \min\{T, U m^\star\}}{\varepsilon \sum_{\ell'} m_{\ell'}}$. -/
theorem akmvWorstCaseError {L : ℕ} [NeZero L] {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l)
    {U ε T : ℝ} (hU : 0 < U) (hε : 0 < ε) (hT : 0 ≤ T) :
    worstCaseError U (ε / 2) (akmvEstimator (L := L) (m := m) T) =
      (∑ l : Fin L, max (U * (m l : ℝ) - T) 0) / (totalSamples m : ℝ) +
        (2 * min T (U * (maxContrib m : ℝ))) / (ε * (totalSamples m : ℝ)) := by
  have hsens := userLevelSensitivity_akmvEstimator hm hU hT
  have hnonneg : 0 ≤ userLevelSensitivity U (akmvEstimator (L := L) (m := m) T) := by
    rw [hsens]
    exact div_nonneg (le_min hT (mul_nonneg hU.le (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  rw [worstCaseError_def, biasError_akmvEstimator hU.le, noiseError_eq hnonneg (half_pos hε),
    hsens, Nat.cast_one, one_mul]
  congr 1
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp

/-- When $0 \le T \le U m^\star$, `akmvWorstCaseError` simplifies to
$\frac{1}{\sum_{\ell'} m_{\ell'}} \sum_{\ell=1}^L \max\{U m_\ell - T, 0\} +
\frac{2 T}{\varepsilon \sum_{\ell'} m_{\ell'}}$. -/
theorem akmvWorstCaseError_of_le {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε T : ℝ} (hU : 0 < U) (hε : 0 < ε) (hT : 0 ≤ T)
    (hTU : T ≤ U * (maxContrib m : ℝ)) :
    worstCaseError U (ε / 2) (akmvEstimator (L := L) (m := m) T) =
      (∑ l : Fin L, max (U * (m l : ℝ) - T) 0) / (totalSamples m : ℝ) +
        (2 * T) / (ε * (totalSamples m : ℝ)) := by
  rw [akmvWorstCaseError hm hU hε hT, min_eq_left hTU]

/-! ### User-average pre-processing -/

/-- Pre-processed dataset replacing every sample of user $\ell$ by that user's sample average
$\frac{1}{m_\ell} \sum_{j=1}^{m_\ell} \mathbf{x}_j^{(\ell)}$ (`experiments.tex:92`). -/
noncomputable def userAvgDataset {L d : ℕ} {m : Fin L → ℕ} (D : Dataset L d m) :
    Dataset L d m :=
  fun l _ ↦ ((m l : ℝ)⁻¹) • ∑ j : Fin (m l), D l j

/-- Unfolding formula for `userAvgDataset`. -/
lemma userAvgDataset_def {L d : ℕ} {m : Fin L → ℕ} (D : Dataset L d m) :
    userAvgDataset D = fun l _ ↦ ((m l : ℝ)⁻¹) • ∑ j : Fin (m l), D l j := by
  unfold userAvgDataset; rfl

/-- Pointwise evaluation of `userAvgDataset`. -/
@[simp]
lemma userAvgDataset_apply {L d : ℕ} {m : Fin L → ℕ} (D : Dataset L d m) (l : Fin L)
    (j : Fin (m l)) :
    userAvgDataset D l j = ((m l : ℝ)⁻¹) • ∑ k : Fin (m l), D l k := by
  rw [userAvgDataset_def]

/-- User-average pre-processing preserves validity in $\Delta_U$ by convexity of $\Delta_U$. -/
theorem userAvgDataset_mem_validDataset {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {D : Dataset L d m} (hD : D ∈ ValidDataset L d m U) :
    userAvgDataset D ∈ ValidDataset L d m U := by
  rw [mem_validDataset_iff] at hD ⊢
  intro l j
  have hm_pos : 0 < m l := Fin.pos j
  have hm_ne : (m l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [userAvgDataset_apply, Finset.smul_sum]
  refine (convex_simplex d U).sum_mem (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    fun k _ ↦ hD l k
  simp [hm_ne]

/-- User-average pre-processing preserves the sample mean `sampleMean` identically. -/
theorem sampleMean_userAvgDataset {L d : ℕ} (m : Fin L → ℕ) (D : Dataset L d m) :
    sampleMean m (userAvgDataset D) = sampleMean m D := by
  rw [sampleMean_def, sampleMean_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hm : m l = 0
  · simp [hm]
  · have hm_ne : (m l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp_rw [userAvgDataset_apply]
    rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hm_ne, one_smul]

/-- Any dataset whose samples are constant within each user is fixed by `userAvgDataset` when
$m_\ell > 0$ for all $\ell$. -/
lemma userAvgDataset_of_const {L d : ℕ} {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l)
    {D : Dataset L d m} (hconst : ∀ l : Fin L, ∀ j k : Fin (m l), D l j = D l k) :
    userAvgDataset D = D := by
  ext l j i
  have hm_ne : (m l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm l).ne'
  rw [userAvgDataset_apply]
  have hsum : (∑ k : Fin (m l), D l k) = (m l : ℕ) • D l j := by
    have hcongr : (∑ k : Fin (m l), D l k) = ∑ _ : Fin (m l), D l j :=
      Finset.sum_congr rfl fun k _ ↦ hconst l k j
    rw [hcongr, Finset.sum_const, Finset.card_fin]
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]

/-- When clipping parameters depend only on the user $\ell$ ($a_j^{(\ell)} = a_\ell$,
$b_j^{(\ell)} = b_\ell$), `clippedMeanEstimator` on `userAvgDataset D` simplifies to a
weighted average of per-user projections of user means. -/
theorem clippedMeanEstimator_userAvgDataset_eq {L d : ℕ} [NeZero d] {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) (a₀ b₀ : Fin L → ℝ)
    (ha : ∀ l j, P.a l j = a₀ l) (hb : ∀ l j, P.b l j = b₀ l) (D : Dataset L d m) :
    clippedMeanEstimator (d := d) P (userAvgDataset D) =
      ((totalSamples m : ℝ)⁻¹) •
        ∑ l : Fin L, (m l : ℝ) •
          canonicalAnnulusProj (a₀ l) (b₀ l) (((m l : ℝ)⁻¹) • userSum D l) := by
  rw [clippedMeanEstimator_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcongr :
      (∑ j : Fin (m l), canonicalAnnulusProj (P.a l j) (P.b l j) (userAvgDataset D l j)) =
      ∑ _ : Fin (m l), canonicalAnnulusProj (a₀ l) (b₀ l) (((m l : ℝ)⁻¹) • userSum D l) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ha l j, hb l j, userAvgDataset_apply, userSum_def]
  rw [hcongr, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

/-- Pre-composing `clippedMeanEstimator` with `userAvgDataset` never increases `worstCaseError`. -/
theorem worstCaseError_userAvg_clippedMeanEstimator_le {L d : ℕ} [NeZero d]
    {m : Fin L → ℕ} {U ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) (P : ClippingParams L m U) :
    worstCaseError U ε (fun D ↦ clippedMeanEstimator (d := d) P (userAvgDataset D)) ≤
      worstCaseError U ε (clippedMeanEstimator (d := d) P) := by
  let fBar : Dataset L d m → (Fin d → ℝ) := clippedMeanEstimator (d := d) P
  let fAvg : Dataset L d m → (Fin d → ℝ) := fun D ↦ fBar (userAvgDataset D)
  have hBddBias :
      BddAbove ((fun D ↦ l1Norm (sampleMean m D - fBar D)) '' ValidDataset L d m U) :=
    bddAbove_biasError_clippedMeanEstimator P
  have hbias_le : biasError U fAvg ≤ biasError U fBar := by
    rw [biasError_def, biasError_def]
    refine csSup_le (Set.Nonempty.image _ (validDataset_nonempty hU)) ?_
    rintro _ ⟨D, hD, rfl⟩
    dsimp only [fAvg]
    rw [← sampleMean_userAvgDataset m D]
    exact le_csSup hBddBias ⟨userAvgDataset D, userAvgDataset_mem_validDataset hD, rfl⟩
  have hsens_upper :
      ∀ r ∈ {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (fAvg D₁ - fAvg D₂)},
        r ≤ userLevelSensitivity U fBar := by
    have hBddS : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (fBar D₁ - fBar D₂)} := by
      rcases eq_or_ne L 0 with rfl | hL
      · refine ⟨0, ?_⟩
        rintro _ ⟨_, _, _, _, hNbr, _⟩
        rw [userLevelNeighbours_def] at hNbr
        rcases hNbr with ⟨l₀, _⟩
        exact Fin.elim0 l₀
      · have _ : NeZero L := ⟨hL⟩
        dsimp only [fBar]
        simpa only [clippedMeanEstimator_eq_with] using
          bddAbove_sensitivity_clippedMeanEstimatorWith_of_two_le (d := d) P
            (fun l j _ hx ↦ isL1Projection_canonicalAnnulusProj (P.a_nonneg l j)
              (P.a_le_b l j) hx)
    rintro _ ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
    rw [userLevelNeighbours_def] at hNbr
    rcases hNbr with ⟨l₀, _, hEq⟩
    dsimp only [fAvg]
    by_cases havg : userAvgDataset D₁ l₀ = userAvgDataset D₂ l₀
    · have heq_all : userAvgDataset D₁ = userAvgDataset D₂ := by
        ext l j i
        by_cases hl : l = l₀
        · subst hl; rw [havg]
        · simp [userAvgDataset_apply, hEq l hl]
      rw [heq_all, sub_self, l1Norm_zero]
      rcases Set.eq_empty_or_nonempty
          {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
            UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (fBar D₁ - fBar D₂)} with hemp | hne
      · rw [userLevelSensitivity_def, hemp, Real.sSup_empty]
      · rcases hne with ⟨r₀, D₁', hD₁', D₂', hD₂', hNbr', rfl⟩
        rw [userLevelSensitivity_def]
        exact (l1Norm_nonneg _).trans (le_csSup hBddS ⟨D₁', hD₁', D₂', hD₂', hNbr', rfl⟩)
    · have hNbrAvg : UserLevelNeighbours (userAvgDataset D₁) (userAvgDataset D₂) := by
        rw [userLevelNeighbours_def]
        refine ⟨l₀, havg, fun l hl ↦ ?_⟩
        ext j i
        simp [userAvgDataset_apply, hEq l hl]
      exact l1Norm_sub_le_userLevelSensitivity hBddS (userAvgDataset_mem_validDataset hD₁)
        (userAvgDataset_mem_validDataset hD₂) hNbrAvg
  have hsens_nonneg_avg : 0 ≤ userLevelSensitivity U fAvg := by
    rcases Set.eq_empty_or_nonempty
        {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
          UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (fAvg D₁ - fAvg D₂)} with hemp | hne
    · rw [userLevelSensitivity_def, hemp, Real.sSup_empty]
    · have hBddAvg : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U,
          ∃ D₂ ∈ ValidDataset L d m U, UserLevelNeighbours D₁ D₂ ∧
          r = l1Norm (fAvg D₁ - fAvg D₂)} := ⟨userLevelSensitivity U fBar, hsens_upper⟩
      rcases hne with ⟨r₀, D₁', hD₁', D₂', hD₂', hNbr', rfl⟩
      rw [userLevelSensitivity_def]
      exact (l1Norm_nonneg _).trans (le_csSup hBddAvg ⟨D₁', hD₁', D₂', hD₂', hNbr', rfl⟩)
  have hsens_le : userLevelSensitivity U fAvg ≤ userLevelSensitivity U fBar := by
    rcases Set.eq_empty_or_nonempty
        {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
          UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (fAvg D₁ - fAvg D₂)} with hemp | hne
    · rw [userLevelSensitivity_def, hemp, Real.sSup_empty]
      rcases Set.eq_empty_or_nonempty
          {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
            UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (fBar D₁ - fBar D₂)} with hemp' | hne'
      · rw [userLevelSensitivity_def, hemp', Real.sSup_empty]
      · have hBddS : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
            UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (fBar D₁ - fBar D₂)} := by
          rcases eq_or_ne L 0 with rfl | hL
          · refine ⟨0, ?_⟩
            rintro _ ⟨_, _, _, _, hNbr, _⟩
            rw [userLevelNeighbours_def] at hNbr
            rcases hNbr with ⟨l₀, _⟩
            exact Fin.elim0 l₀
          · have _ : NeZero L := ⟨hL⟩
            dsimp only [fBar]
            simpa only [clippedMeanEstimator_eq_with] using
              bddAbove_sensitivity_clippedMeanEstimatorWith_of_two_le (d := d) P
                (fun l j _ hx ↦ isL1Projection_canonicalAnnulusProj (P.a_nonneg l j)
                  (P.a_le_b l j) hx)
        rcases hne' with ⟨r₀, D₁', hD₁', D₂', hD₂', hNbr', rfl⟩
        rw [userLevelSensitivity_def]
        exact (l1Norm_nonneg _).trans (le_csSup hBddS ⟨D₁', hD₁', D₂', hD₂', hNbr', rfl⟩)
    · rw [userLevelSensitivity_def]
      exact csSup_le hne hsens_upper
  have hsens_nonneg_bar : 0 ≤ userLevelSensitivity U fBar :=
    hsens_nonneg_avg.trans hsens_le
  have hnoise_le : noiseError U ε fAvg ≤ noiseError U ε fBar := by
    rw [noiseError_eq hsens_nonneg_avg hε, noiseError_eq hsens_nonneg_bar hε]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsens_le (Nat.cast_nonneg d)) hε.le
  rw [worstCaseError_def, worstCaseError_def]
  exact add_le_add hbias_le hnoise_le

/-- In dimension $d = 1$, user-average pre-processing preserves the exact worst-case error of
`clippedMeanEstimator`. -/
theorem worstCaseError_userAvg_clippedMeanEstimator_dim_one {L : ℕ} [NeZero L]
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) :
    worstCaseError U ε (fun D ↦ clippedMeanEstimator (d := 1) P (userAvgDataset D)) =
      worstCaseError U ε (clippedMeanEstimator (d := 1) P) := by
  let fBar : Dataset L 1 m → (Fin 1 → ℝ) := clippedMeanEstimator (d := 1) P
  let fAvg : Dataset L 1 m → (Fin 1 → ℝ) := fun D ↦ fBar (userAvgDataset D)
  apply le_antisymm
  · exact worstCaseError_userAvg_clippedMeanEstimator_le hU.le hε P
  · have hBddBias :
        BddAbove ((fun D ↦ l1Norm (sampleMean m D - fAvg D)) '' ValidDataset L 1 m U) := by
      refine ⟨(∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) /
        (totalSamples m : ℝ), ?_⟩
      rintro _ ⟨D, hD, rfl⟩
      dsimp only [fAvg]
      rw [← sampleMean_userAvgDataset m D]
      exact l1Norm_sampleMean_sub_clippedMeanEstimator_le P (userAvgDataset_mem_validDataset hD)
    have hbias_ge : biasError U fBar ≤ biasError U fAvg := by
      rw [biasError_clippedMeanEstimator_dim_one hU.le P]
      refine (div_le_div_of_nonneg_right le_rfl (Nat.cast_nonneg _)).trans ?_
      rcases max_cases (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
            (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]
        let D0 : Dataset L 1 m := 0
        have hD0 : D0 ∈ ValidDataset L 1 m U := zero_mem_validDataset hU.le
        have hfix : userAvgDataset D0 = D0 :=
          userAvgDataset_of_const hm fun _ _ _ ↦ rfl
        have hval :
            l1Norm (sampleMean m D0 - fAvg D0) =
              (∑ l : Fin L, ∑ j : Fin (m l), P.a l j) / (totalSamples m : ℝ) := by
          dsimp only [fAvg, fBar]
          rw [hfix, l1Norm_sampleMean_sub_clippedMeanEstimator, div_eq_inv_mul]
          congr 1
          have hsum :
              (∑ l : Fin L, ∑ j : Fin (m l),
                (D0 l j 0 - canonicalAnnulusProj (P.a l j) (P.b l j) (D0 l j) 0)) =
              -(∑ l : Fin L, ∑ j : Fin (m l), P.a l j) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [D0, Pi.zero_apply]
            rw [canonicalAnnulusProj_dim_one_apply (P.a_nonneg l j) (P.a_le_b l j)
              (zero_mem_simplex hU.le)]
            change (0 : ℝ) - intervalProj (P.a l j) (P.b l j) 0 = -P.a l j
            rw [intervalProj_of_le_left (P.a_le_b l j) (P.a_nonneg l j), zero_sub]
          simp only [l1Norm_def, Fin.sum_univ_one, Finset.sum_apply, Pi.sub_apply]
          rw [hsum, abs_neg,
            abs_of_nonneg (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦
              P.a_nonneg l j)]
        rw [← hval, biasError_def]
        exact le_csSup hBddBias ⟨D0, hD0, rfl⟩
      · rw [hmax]
        let DU : Dataset L 1 m := fun _ _ _ ↦ U
        have hDU : DU ∈ ValidDataset L 1 m U :=
          mem_validDataset_iff.mpr fun _ _ ↦ mem_simplex_mk (fun _ ↦ hU.le) (by simp [DU])
        have hfix : userAvgDataset DU = DU :=
          userAvgDataset_of_const hm fun _ _ _ ↦ rfl
        have hval :
            l1Norm (sampleMean m DU - fAvg DU) =
              (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ) := by
          dsimp only [fAvg, fBar]
          rw [hfix, l1Norm_sampleMean_sub_clippedMeanEstimator, div_eq_inv_mul]
          congr 1
          have hsum :
              (∑ l : Fin L, ∑ j : Fin (m l),
                (DU l j 0 - canonicalAnnulusProj (P.a l j) (P.b l j) (DU l j) 0)) =
              ∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j) := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hDUj : DU l j ∈ simplex 1 U := (mem_validDataset_iff.mp hDU) l j
            rw [canonicalAnnulusProj_dim_one_apply (P.a_nonneg l j) (P.a_le_b l j) hDUj]
            change U - intervalProj (P.a l j) (P.b l j) U = U - P.b l j
            rw [intervalProj_of_right_le (P.b_le_U l j)]
          simp only [l1Norm_def, Fin.sum_univ_one, Finset.sum_apply, Pi.sub_apply]
          rw [hsum,
            abs_of_nonneg (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦
              sub_nonneg.mpr (P.b_le_U l j))]
        rw [← hval, biasError_def]
        exact le_csSup hBddBias ⟨DU, hDU, rfl⟩
    have hBddS : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L 1 m U, ∃ D₂ ∈ ValidDataset L 1 m U,
        UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (fAvg D₁ - fAvg D₂)} := by
      refine ⟨(Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), (P.b l j - P.a l j)) / (totalSamples m : ℝ), ?_⟩
      rintro _ ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
      rw [userLevelNeighbours_def] at hNbr
      rcases hNbr with ⟨l₀, _, hEq⟩
      dsimp only [fAvg, fBar]
      by_cases havg : userAvgDataset D₁ l₀ = userAvgDataset D₂ l₀
      · have heq_all : userAvgDataset D₁ = userAvgDataset D₂ := by
          ext l j i
          by_cases hl : l = l₀
          · subst hl; rw [havg]
          · simp [userAvgDataset_apply, hEq l hl]
        rw [heq_all, sub_self, l1Norm_zero]
        refine div_nonneg ?_ (Nat.cast_nonneg _)
        exact (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.a_le_b 0 j)).trans
          (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
            (Finset.mem_univ 0))
      · have hNbrAvg : UserLevelNeighbours (userAvgDataset D₁) (userAvgDataset D₂) := by
          rw [userLevelNeighbours_def]
          refine ⟨l₀, havg, fun l hl ↦ ?_⟩
          ext j i
          simp [userAvgDataset_apply, hEq l hl]
        exact l1Norm_clippedMeanEstimator_sub_le_dim_one P (userAvgDataset_mem_validDataset hD₁)
          (userAvgDataset_mem_validDataset hD₂) hNbrAvg
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
    let D₁ : Dataset L 1 m := 0
    let u : Fin (m l₀) → (Fin 1 → ℝ) := fun _ _ ↦ U
    let D₂ : Dataset L 1 m := Function.update D₁ l₀ u
    have hne : D₁ l₀ ≠ u := by
      intro hEq
      have h0 : D₁ l₀ ⟨0, hm l₀⟩ 0 = u ⟨0, hm l₀⟩ 0 := by rw [hEq]
      change (0 : ℝ) = U at h0
      linarith
    have hD₁ : D₁ ∈ ValidDataset L 1 m U := zero_mem_validDataset hU.le
    have hD₂ : D₂ ∈ ValidDataset L 1 m U := by
      rw [mem_validDataset_iff]
      intro l j
      dsimp only [D₂]
      by_cases hl : l = l₀
      · subst hl; rw [Function.update_self]; exact mem_simplex_mk (fun _ ↦ hU.le) (by simp [u])
      · rw [Function.update_of_ne hl]; exact zero_mem_simplex hU.le
    have hfix1 : userAvgDataset D₁ = D₁ := userAvgDataset_of_const hm fun _ _ _ ↦ rfl
    have hfix2 : userAvgDataset D₂ = D₂ := by
      refine userAvgDataset_of_const hm fun l j k ↦ ?_
      dsimp only [D₂]
      by_cases hl : l = l₀
      · subst hl; simp [u]
      · simp [Function.update_of_ne hl, D₁]
    have hsens_ge : userLevelSensitivity U fBar ≤ userLevelSensitivity U fAvg := by
      rw [userLevelSensitivity_clippedMeanEstimator_dim_one hm hU P, hl₀]
      have hval :
          l1Norm (fAvg D₁ - fAvg D₂) =
            (∑ j : Fin (m l₀), (P.b l₀ j - P.a l₀ j)) / (totalSamples m : ℝ) := by
        dsimp only [fAvg, fBar]
        rw [hfix1, hfix2]
        have hsub :
            clippedMeanEstimator (d := 1) P D₁ - clippedMeanEstimator (d := 1) P D₂ =
              ((totalSamples m : ℝ)⁻¹) •
                ∑ j : Fin (m l₀),
                  (canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j) -
                   canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j)) := by
          rw [clippedMeanEstimator_def, clippedMeanEstimator_def, ← smul_sub,
            ← Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single l₀]
          · rw [← Finset.sum_sub_distrib]
          · intro l _ hl
            dsimp only [D₂]
            rw [Function.update_of_ne hl, sub_self]
          · simp
        rw [hsub, l1Norm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_inv_mul]
        congr 1
        simp only [l1Norm_def, Fin.sum_univ_one, Finset.sum_apply, Pi.sub_apply, D₂,
          Function.update_self]
        have hsum :
            (∑ j : Fin (m l₀),
              (canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j) 0 -
               canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (u j) 0)) =
            -(∑ j : Fin (m l₀), (P.b l₀ j - P.a l₀ j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hu : u j ∈ simplex 1 U := mem_simplex_mk (fun _ ↦ hU.le) (by simp [u])
          simp only [D₁, Pi.zero_apply]
          rw [canonicalAnnulusProj_dim_one_apply (P.a_nonneg l₀ j) (P.a_le_b l₀ j)
              (zero_mem_simplex hU.le),
            canonicalAnnulusProj_dim_one_apply (P.a_nonneg l₀ j) (P.a_le_b l₀ j) hu]
          change intervalProj (P.a l₀ j) (P.b l₀ j) 0 -
            intervalProj (P.a l₀ j) (P.b l₀ j) U = -(P.b l₀ j - P.a l₀ j)
          rw [intervalProj_of_le_left (P.a_le_b l₀ j) (P.a_nonneg l₀ j),
            intervalProj_of_right_le (P.b_le_U l₀ j)]
          ring
        rw [hsum, abs_neg,
          abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.a_le_b l₀ j))]
      rw [← hval, userLevelSensitivity_def]
      exact le_csSup hBddS ⟨D₁, hD₁, D₂, hD₂, userLevelNeighbours_update D₁ l₀ u hne, rfl⟩
    have hnonneg_bar : 0 ≤ userLevelSensitivity U fBar := by
      rw [userLevelSensitivity_clippedMeanEstimator_dim_one hm hU P]
      refine div_nonneg ?_ (Nat.cast_nonneg _)
      exact (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.a_le_b 0 j)).trans
        (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
          (Finset.mem_univ 0))
    have hnoise_ge : noiseError U ε fBar ≤ noiseError U ε fAvg := by
      rw [noiseError_eq hnonneg_bar hε, noiseError_eq (hnonneg_bar.trans hsens_ge) hε]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsens_ge (Nat.cast_nonneg 1)) hε.le
    rw [worstCaseError_def, worstCaseError_def]
    exact add_le_add hbias_ge hnoise_ge

/-- For $d \ge 2$ and user-level clipping parameters ($a_j^{(\ell)} = a_\ell$,
$b_j^{(\ell)} = b_\ell$), user-average pre-processing preserves the exact worst-case error of
`clippedMeanEstimator`. -/
theorem worstCaseError_userAvg_clippedMeanEstimator_of_two_le {L d : ℕ} [NeZero L] [NeZero d]
    (hd : 2 ≤ d) {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U)
    (hε : 0 < ε) (P : ClippingParams L m U) (a₀ b₀ : Fin L → ℝ)
    (ha : ∀ l j, P.a l j = a₀ l) (hb : ∀ l j, P.b l j = b₀ l) :
    worstCaseError U ε (fun D ↦ clippedMeanEstimator (d := d) P (userAvgDataset D)) =
      worstCaseError U ε (clippedMeanEstimator (d := d) P) := by
  let fBar : Dataset L d m → (Fin d → ℝ) := clippedMeanEstimator (d := d) P
  let fAvg : Dataset L d m → (Fin d → ℝ) := fun D ↦ fBar (userAvgDataset D)
  apply le_antisymm
  · exact worstCaseError_userAvg_clippedMeanEstimator_le hU.le hε P
  · have hBddBias :
        BddAbove ((fun D ↦ l1Norm (sampleMean m D - fAvg D)) '' ValidDataset L d m U) := by
      refine ⟨(∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) /
        (totalSamples m : ℝ), ?_⟩
      rintro _ ⟨D, hD, rfl⟩
      dsimp only [fAvg]
      rw [← sampleMean_userAvgDataset m D]
      exact l1Norm_sampleMean_sub_clippedMeanEstimator_le P (userAvgDataset_mem_validDataset hD)
    let Dstar : Dataset L d m := fun l j ↦
      if U - P.b l j ≤ P.a l j then (0 : Fin d → ℝ) else singleVec 0 U
    have hDstar : Dstar ∈ ValidDataset L d m U := by
      rw [mem_validDataset_iff]
      intro l j
      dsimp only [Dstar]
      split_ifs
      · exact zero_mem_simplex hU.le
      · exact singleVec_mem_simplex 0 hU.le le_rfl
    have hfix_star : userAvgDataset Dstar = Dstar := by
      refine userAvgDataset_of_const hm fun l j k ↦ ?_
      dsimp only [Dstar]
      rw [ha l j, hb l j, ha l k, hb l k]
    have h0_ne_last : (0 : Fin d) ≠ lastIdx d := zero_ne_lastIdx hd
    have hbias_ge : biasError U fBar ≤ biasError U fAvg := by
      rw [biasError_clippedMeanEstimator_of_two_le hd hU P]
      have hdiff : ∀ l j,
          Dstar l j - canonicalAnnulusProj (P.a l j) (P.b l j) (Dstar l j) =
            if U - P.b l j ≤ P.a l j then
              -singleVec (lastIdx d) (P.a l j)
            else
              singleVec 0 (U - P.b l j) := by
        intro l j
        dsimp only [Dstar]
        split_ifs
        · rw [canonicalAnnulusProj_zero (P.a_nonneg l j) (P.a_le_b l j), zero_sub]
        · rw [canonicalAnnulusProj_singleVec_top (P.a_le_b l j) (P.b_le_U l j) hU 0]
          ext i
          simp only [Pi.sub_apply, singleVec_apply]
          split_ifs <;> ring
      have hval :
          l1Norm (sampleMean m Dstar - fAvg Dstar) =
            (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) /
              (totalSamples m : ℝ) := by
        dsimp only [fAvg, fBar]
        rw [hfix_star, l1Norm_sampleMean_sub_clippedMeanEstimator, div_eq_inv_mul]
        congr 1
        simp_rw [hdiff]
        let S_a : ℝ := ∑ l : Fin L, ∑ j : Fin (m l),
          if U - P.b l j ≤ P.a l j then P.a l j else 0
        let S_b : ℝ := ∑ l : Fin L, ∑ j : Fin (m l),
          if U - P.b l j ≤ P.a l j then 0 else (U - P.b l j)
        have hSa_nonneg : 0 ≤ S_a := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ by
          split_ifs
          · exact P.a_nonneg l j
          · exact le_rfl
        have hSb_nonneg : 0 ≤ S_b := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ by
          split_ifs
          · exact le_rfl
          · linarith [P.b_le_U l j]
        have hvec :
            (∑ l : Fin L, ∑ j : Fin (m l),
              (if U - P.b l j ≤ P.a l j then
                -singleVec (lastIdx d) (P.a l j)
              else
                singleVec (0 : Fin d) (U - P.b l j))) =
            singleVec (0 : Fin d) S_b - singleVec (lastIdx d) S_a := by
          ext i
          simp only [Finset.sum_apply, Pi.sub_apply, singleVec_apply, S_a, S_b]
          by_cases hi0 : i = 0
          · subst hi0
            simp only [↓reduceIte, h0_ne_last, sub_zero]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp [h0_ne_last]
          · simp only [hi0, ↓reduceIte, zero_sub]
            by_cases hil : i = lastIdx d
            · subst hil
              simp only [↓reduceIte]
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> simp [hi0]
            · simp only [hil, ↓reduceIte, neg_zero]
              refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs <;> simp [hi0, hil]
        rw [hvec, l1Norm_def]
        have hpair : ({0, lastIdx d} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair h0_ne_last]
          simp only [Pi.sub_apply, singleVec_apply, ↓reduceIte, h0_ne_last, h0_ne_last.symm,
            sub_zero, zero_sub, abs_neg, abs_of_nonneg hSb_nonneg, abs_of_nonneg hSa_nonneg]
          dsimp only [S_a, S_b]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hle
          · rw [zero_add, max_eq_left hle]
          · rw [add_zero, max_eq_right (not_le.mp hle).le]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [singleVec_apply, hi.1, hi.2]
      rw [← hval, biasError_def]
      exact le_csSup hBddBias ⟨Dstar, hDstar, rfl⟩
    have hBddS : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (fAvg D₁ - fAvg D₂)} := by
      refine ⟨(2 * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), P.b l j) / (totalSamples m : ℝ), ?_⟩
      rintro _ ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
      rw [userLevelNeighbours_def] at hNbr
      rcases hNbr with ⟨l₀, _, hEq⟩
      dsimp only [fAvg, fBar]
      by_cases havg : userAvgDataset D₁ l₀ = userAvgDataset D₂ l₀
      · have heq_all : userAvgDataset D₁ = userAvgDataset D₂ := by
          ext l j i
          by_cases hl : l = l₀
          · subst hl; rw [havg]
          · simp [userAvgDataset_apply, hEq l hl]
        rw [heq_all, sub_self, l1Norm_zero]
        refine div_nonneg (mul_nonneg (by norm_num) ?_) (Nat.cast_nonneg _)
        exact (Finset.sum_nonneg fun j _ ↦ P.b_nonneg 0 j).trans
          (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), P.b l j) (Finset.mem_univ 0))
      · have hNbrAvg : UserLevelNeighbours (userAvgDataset D₁) (userAvgDataset D₂) := by
          rw [userLevelNeighbours_def]
          refine ⟨l₀, havg, fun l hl ↦ ?_⟩
          ext j i
          simp [userAvgDataset_apply, hEq l hl]
        rw [clippedMeanEstimator_eq_with]
        exact l1Norm_clippedMeanEstimatorWith_sub_le_of_two_le P
          (fun l j _ hx ↦ isL1Projection_canonicalAnnulusProj (P.a_nonneg l j) (P.a_le_b l j) hx)
          (userAvgDataset_mem_validDataset hD₁) (userAvgDataset_mem_validDataset hD₂) hNbrAvg
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin L ↦ ∑ j : Fin (m l), P.b l j)
    let D₁ : Dataset L d m := fun _ _ ↦ singleVec 0 U
    let u : Fin (m l₀) → (Fin d → ℝ) := fun _ ↦ singleVec (lastIdx d) U
    let D₂ : Dataset L d m := Function.update D₁ l₀ u
    have hne : D₁ l₀ ≠ u := by
      intro hEq
      have h0 : D₁ l₀ ⟨0, hm l₀⟩ 0 = u ⟨0, hm l₀⟩ 0 := by rw [hEq]
      simp only [D₁, u, singleVec_apply, ↓reduceIte, h0_ne_last] at h0
      linarith
    have hD₁ : D₁ ∈ ValidDataset L d m U :=
      mem_validDataset_iff.mpr fun _ _ ↦ singleVec_mem_simplex 0 hU.le le_rfl
    have hD₂ : D₂ ∈ ValidDataset L d m U := by
      rw [mem_validDataset_iff]
      intro l j
      dsimp only [D₂]
      by_cases hl : l = l₀
      · subst hl; rw [Function.update_self]; exact singleVec_mem_simplex (lastIdx d) hU.le le_rfl
      · rw [Function.update_of_ne hl]; exact singleVec_mem_simplex 0 hU.le le_rfl
    have hfix1 : userAvgDataset D₁ = D₁ := userAvgDataset_of_const hm fun _ _ _ ↦ rfl
    have hfix2 : userAvgDataset D₂ = D₂ := by
      refine userAvgDataset_of_const hm fun l j k ↦ ?_
      dsimp only [D₂]
      by_cases hl : l = l₀
      · subst hl; simp [u]
      · simp [Function.update_of_ne hl, D₁]
    have hsens_ge : userLevelSensitivity U fBar ≤ userLevelSensitivity U fAvg := by
      rw [userLevelSensitivity_clippedMeanEstimator_of_two_le hd hm hU P, hl₀]
      have hval :
          l1Norm (fAvg D₁ - fAvg D₂) =
            (2 * ∑ j : Fin (m l₀), P.b l₀ j) / (totalSamples m : ℝ) := by
        dsimp only [fAvg, fBar]
        rw [hfix1, hfix2]
        have hsub :
            clippedMeanEstimator (d := d) P D₁ - clippedMeanEstimator (d := d) P D₂ =
              ((totalSamples m : ℝ)⁻¹) •
                ∑ j : Fin (m l₀),
                  (canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j) -
                   canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j)) := by
          rw [clippedMeanEstimator_def, clippedMeanEstimator_def, ← smul_sub,
            ← Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single l₀]
          · rw [← Finset.sum_sub_distrib]
          · intro l _ hl
            dsimp only [D₂]
            rw [Function.update_of_ne hl, sub_self]
          · simp
        rw [hsub, l1Norm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_inv_mul]
        congr 1
        have hterm : ∀ j : Fin (m l₀),
            canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j) -
            canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j) =
            singleVec 0 (P.b l₀ j) - singleVec (lastIdx d) (P.b l₀ j) := by
          intro j
          dsimp only [D₁, D₂, u]
          rw [Function.update_self,
            canonicalAnnulusProj_singleVec_top (P.a_le_b l₀ j) (P.b_le_U l₀ j) hU 0,
            canonicalAnnulusProj_singleVec_top (P.a_le_b l₀ j) (P.b_le_U l₀ j) hU (lastIdx d)]
        simp_rw [hterm]
        let Sb : ℝ := ∑ j : Fin (m l₀), P.b l₀ j
        have hSb_nonneg : 0 ≤ Sb := Finset.sum_nonneg fun j _ ↦ P.b_nonneg l₀ j
        have hvec :
            (∑ j : Fin (m l₀), (singleVec (0 : Fin d) (P.b l₀ j) -
              singleVec (lastIdx d) (P.b l₀ j))) =
            singleVec (0 : Fin d) Sb - singleVec (lastIdx d) Sb := by
          ext i
          simp only [Finset.sum_apply, Pi.sub_apply, singleVec_apply, Finset.sum_sub_distrib, Sb]
          split_ifs <;> simp
        rw [hvec, l1Norm_def]
        have hpair : ({0, lastIdx d} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair h0_ne_last]
          simp only [Pi.sub_apply, singleVec_apply, ↓reduceIte, h0_ne_last, h0_ne_last.symm,
            sub_zero, zero_sub, abs_neg, abs_of_nonneg hSb_nonneg]
          ring
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [singleVec_apply, hi.1, hi.2]
      rw [← hval, userLevelSensitivity_def]
      exact le_csSup hBddS ⟨D₁, hD₁, D₂, hD₂, userLevelNeighbours_update D₁ l₀ u hne, rfl⟩
    have hnonneg_bar : 0 ≤ userLevelSensitivity U fBar := by
      rw [userLevelSensitivity_clippedMeanEstimator_of_two_le hd hm hU P]
      refine div_nonneg (mul_nonneg (by norm_num) ?_) (Nat.cast_nonneg _)
      exact (Finset.sum_nonneg fun j _ ↦ P.b_nonneg 0 j).trans
        (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), P.b l j) (Finset.mem_univ 0))
    have hnoise_ge : noiseError U ε fBar ≤ noiseError U ε fAvg := by
      rw [noiseError_eq hnonneg_bar hε, noiseError_eq (hnonneg_bar.trans hsens_ge) hε]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsens_ge (Nat.cast_nonneg d)) hε.le
    rw [worstCaseError_def, worstCaseError_def]
    exact add_le_add hbias_ge hnoise_ge

end Papers.arxiv_2502_04749
