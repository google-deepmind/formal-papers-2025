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

public import Papers.arxiv_2502_04749.ClippingBias

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# User-Level Sensitivity and Worst-Case Error of Clipping (Lemma III.3 & Proposition III.1)

This module formalizes Lemma III.3 and Proposition III.1 of V. Arvind Rameshwar and Anshoo Tandon,
*Bounding User Contributions for User-Level Differentially Private Mean Estimation*
(`arXiv:2502.04749v5`, `bounding.tex:67-82, 114-132`):

1. **User-level sensitivity $\Delta_{\overline{f}}$ and Laplace noise error
   $\eta^{(d)}(\overline{f})$** (Lemma III.3 `\label{lem:proj3}`):
   - for $d = 1$,
     $\Delta_{\overline{f}} = \frac{\max_{\ell \le L} \sum_{j \le m_\ell}
     (b_j^{(\ell)} - a_j^{(\ell)})}{\sum_{\ell'\le L} m_{\ell'}}$
     (`userLevelSensitivity_clippedMeanEstimator_dim_one`) and
     $\eta^{(1)}(\overline{f}) = \frac{\max_{\ell \le L} \sum_{j \le m_\ell}
     (b_j^{(\ell)} - a_j^{(\ell)})}{\varepsilon \cdot \sum_{\ell'\le L} m_{\ell'}}$
     (`noiseError_clippedMeanEstimator_dim_one`);
   - for $d \ge 2$,
     $\Delta_{\overline{f}} = \frac{2 \max_{\ell \le L} \sum_{j \le m_\ell} b_j^{(\ell)}}
     {\sum_{\ell'\le L} m_{\ell'}}$
     (`userLevelSensitivity_clippedMeanEstimator_of_two_le`, proved both for
     `clippedMeanEstimator` and for any $\ell_1$-projection selector onto
     $\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$) and
     $\eta^{(d)}(\overline{f}) = \frac{2d \cdot \max_{\ell \le L} \sum_{j \le m_\ell} b_j^{(\ell)}}
     {\varepsilon \cdot \sum_{\ell'\le L} m_{\ell'}}$
     (`noiseError_clippedMeanEstimator_of_two_le`).
2. **Worst-case estimation error $E_{\overline{f}}^{(d)}$** (Proposition III.1
   `\label{lem:worst-case}`):
   - for $d \ge 2$, exact formula `worstCaseError_clippedMeanEstimator_of_two_le` (and universal
     upper bound `worstCaseError_clippedMeanEstimatorWith_le_of_two_le` for any $\ell_1$-projection
     selector);
   - for $d = 1$, exact formula `worstCaseError_clippedMeanEstimator_dim_one`, sum-of-maxima upper
     bound `worstCaseError_clippedMeanEstimator_dim_one_le`, and equality on the symmetric family
     $a_j^{(\ell)} + b_j^{(\ell)} = U$
     (`worstCaseError_clippedMeanEstimator_dim_one_eq_of_symmetric`).

## Main declarations

- `Papers.arxiv_2502_04749.userLevelSensitivity_clippedMeanEstimator_dim_one`,
  `Papers.arxiv_2502_04749.userLevelSensitivity_clippedMeanEstimator_of_two_le`,
  `Papers.arxiv_2502_04749.userLevelSensitivity_clippedMeanEstimatorWith_of_two_le`
- `Papers.arxiv_2502_04749.noiseError_clippedMeanEstimator_dim_one`,
  `Papers.arxiv_2502_04749.noiseError_clippedMeanEstimator_of_two_le`
- `Papers.arxiv_2502_04749.worstCaseError_clippedMeanEstimator_of_two_le`,
  `Papers.arxiv_2502_04749.worstCaseError_clippedMeanEstimator_dim_one`,
  `Papers.arxiv_2502_04749.worstCaseError_clippedMeanEstimatorWith_dim_one_eq`,
  `Papers.arxiv_2502_04749.paperWorstCaseErrorDimOne`,
  `Papers.arxiv_2502_04749.worstCaseError_clippedMeanEstimator_dim_one_le`,
  `Papers.arxiv_2502_04749.worstCaseError_clippedMeanEstimator_dim_one_eq_of_symmetric`,
  `Papers.arxiv_2502_04749.errata_prop_worst_case_d_eq_one_counterexample`

## Source correspondence

- `bounding.tex:114-131` (Lemma III.3 `\label{lem:proj3}`):
  `userLevelSensitivity_clippedMeanEstimator_dim_one`,
  `userLevelSensitivity_clippedMeanEstimator_of_two_le`,
  `noiseError_clippedMeanEstimator_dim_one`, `noiseError_clippedMeanEstimator_of_two_le`.
- `bounding.tex:70-82, 132` (Proposition III.1 `\label{lem:worst-case}`):
  `worstCaseError_clippedMeanEstimator_of_two_le`,
  `worstCaseError_clippedMeanEstimator_dim_one`,
  `worstCaseError_clippedMeanEstimatorWith_dim_one_eq`, `paperWorstCaseErrorDimOne`,
  `worstCaseError_clippedMeanEstimator_dim_one_le`,
  `worstCaseError_clippedMeanEstimator_dim_one_eq_of_symmetric`,
  `errata_prop_worst_case_d_eq_one_counterexample`.

## Formalization Notes

- Proposition III.1 (`\label{lem:worst-case}`, `bounding.tex:74-76`) inherits the $d = 1$ bias term
  from Lemma III.2; see `worstCaseError_clippedMeanEstimator_dim_one`,
  `worstCaseError_clippedMeanEstimator_dim_one_le`,
  `worstCaseError_clippedMeanEstimator_dim_one_eq_of_symmetric`,
  `errata_prop_worst_case_d_eq_one_counterexample`, and
  `errata_lem_proj2_d_eq_one_counterexample`.
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2502_04749

/-! ### Lemma III.3: User-level sensitivity $\Delta_{\overline{f}}$ and noise error -/

/-- Upper bound on the user-level sensitivity of `clippedMeanEstimator` in dimension $d = 1$: for
any user-level neighbours $\mathcal{D}_1, \mathcal{D}_2 \in \mathsf{D}$,
$\lVert \overline{f}(\mathcal{D}_1) - \overline{f}(\mathcal{D}_2)\rVert_1 \le
\frac{\max_{\ell \le L} \sum_{j \le m_\ell} (b_j^{(\ell)} - a_j^{(\ell)})}{\sum_{\ell'\le L}
m_{\ell'}}$. -/
lemma l1Norm_clippedMeanEstimator_sub_le_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) {D₁ D₂ : Dataset L 1 m}
    (hD₁ : D₁ ∈ ValidDataset L 1 m U) (hD₂ : D₂ ∈ ValidDataset L 1 m U)
    (hNbr : UserLevelNeighbours D₁ D₂) :
    l1Norm (clippedMeanEstimator (d := 1) P D₁ - clippedMeanEstimator (d := 1) P D₂) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), (P.b l j - P.a l j)) / (totalSamples m : ℝ) := by
  rw [mem_validDataset_iff] at hD₁ hD₂
  rw [userLevelNeighbours_def] at hNbr
  rcases hNbr with ⟨l₀, _, hEq⟩
  have hsub :
      clippedMeanEstimator (d := 1) P D₁ - clippedMeanEstimator (d := 1) P D₂ =
        ((totalSamples m : ℝ)⁻¹) •
          ∑ j : Fin (m l₀),
            (canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j) -
             canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j)) := by
    rw [clippedMeanEstimator_def, clippedMeanEstimator_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single l₀]
    · rw [← Finset.sum_sub_distrib]
    · intro l _ hl
      rw [hEq l hl, sub_self]
    · simp
  rw [hsub, l1Norm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m))),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m)))
  calc
    l1Norm (∑ j : Fin (m l₀),
        (canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j) -
         canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j)))
      ≤ ∑ j : Fin (m l₀),
          l1Norm (canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j) -
                  canonicalAnnulusProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j)) :=
      l1Norm_sum_le Finset.univ _
    _ ≤ ∑ j : Fin (m l₀), (P.b l₀ j - P.a l₀ j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [l1Norm_def, Fin.sum_univ_one, Pi.sub_apply,
        canonicalAnnulusProj_dim_one_apply (P.a_nonneg l₀ j) (P.a_le_b l₀ j) (hD₁ l₀ j),
        canonicalAnnulusProj_dim_one_apply (P.a_nonneg l₀ j) (P.a_le_b l₀ j) (hD₂ l₀ j)]
      have h1 := intervalProj_mem_Icc (P.a_le_b l₀ j) (D₁ l₀ j 0)
      have h2 := intervalProj_mem_Icc (P.a_le_b l₀ j) (D₂ l₀ j 0)
      rw [abs_le]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    _ ≤ Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
          ∑ j : Fin (m l), (P.b l j - P.a l j) :=
      Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
        (Finset.mem_univ l₀)

/-- Boundedness above of the user-level sensitivity set in dimension $d = 1$. -/
lemma bddAbove_sensitivity_clippedMeanEstimator_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    {U : ℝ} (P : ClippingParams L m U) :
    BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L 1 m U, ∃ D₂ ∈ ValidDataset L 1 m U,
      UserLevelNeighbours D₁ D₂ ∧
        r = l1Norm (clippedMeanEstimator (d := 1) P D₁ -
                    clippedMeanEstimator (d := 1) P D₂)} := by
  refine ⟨(Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
    ∑ j : Fin (m l), (P.b l j - P.a l j)) / (totalSamples m : ℝ), ?_⟩
  rintro _ ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
  exact l1Norm_clippedMeanEstimator_sub_le_dim_one P hD₁ hD₂ hNbr

/-- Exact user-level sensitivity $\Delta_{\overline{f}}$ in dimension $d = 1$:
$\Delta_{\overline{f}} =
\frac{\max_{\ell \le L} \sum_{j \le m_\ell} (b_j^{(\ell)} - a_j^{(\ell)})}{\sum_{\ell'\le L}
m_{\ell'}}$. -/
theorem userLevelSensitivity_clippedMeanEstimator_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U : ℝ} (hU : 0 < U) (P : ClippingParams L m U) :
    userLevelSensitivity U (clippedMeanEstimator (d := 1) P) =
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), (P.b l j - P.a l j)) / (totalSamples m : ℝ) := by
  classical
  have hNonempty :
      {r : ℝ | ∃ D₁ ∈ ValidDataset L 1 m U, ∃ D₂ ∈ ValidDataset L 1 m U,
        UserLevelNeighbours D₁ D₂ ∧
          r = l1Norm (clippedMeanEstimator (d := 1) P D₁ -
                      clippedMeanEstimator (d := 1) P D₂)}.Nonempty := by
    let D₁ : Dataset L 1 m := 0
    let u : Fin (m 0) → (Fin 1 → ℝ) := fun _ _ ↦ U
    let D₂ : Dataset L 1 m := Function.update D₁ 0 u
    have hne : D₁ 0 ≠ u := by
      intro hEq
      have h0 : D₁ 0 ⟨0, hm 0⟩ 0 = u ⟨0, hm 0⟩ 0 := by rw [hEq]
      change (0 : ℝ) = U at h0
      linarith
    have hD₁ : D₁ ∈ ValidDataset L 1 m U := zero_mem_validDataset hU.le
    have hD₂ : D₂ ∈ ValidDataset L 1 m U := by
      rw [mem_validDataset_iff]
      intro l j
      dsimp only [D₂]
      by_cases hl : l = 0
      · subst hl
        rw [Function.update_self]
        exact mem_simplex_mk (fun _ ↦ hU.le) (by simp [u])
      · rw [Function.update_of_ne hl]
        exact zero_mem_simplex hU.le
    exact ⟨_, D₁, hD₁, D₂, hD₂, userLevelNeighbours_update D₁ 0 u hne, rfl⟩
  apply le_antisymm
  · rw [userLevelSensitivity_def]
    refine csSup_le hNonempty ?_
    rintro _ ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
    exact l1Norm_clippedMeanEstimator_sub_le_dim_one P hD₁ hD₂ hNbr
  · obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
    rw [hl₀]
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
    have hval :
        l1Norm (clippedMeanEstimator (d := 1) P D₁ - clippedMeanEstimator (d := 1) P D₂) =
          (∑ j : Fin (m l₀), (P.b l₀ j - P.a l₀ j)) / (totalSamples m : ℝ) := by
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
      rw [hsub, l1Norm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m))),
        div_eq_inv_mul]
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
        have hD₁j : D₁ l₀ j ∈ simplex 1 U := (mem_validDataset_iff.mp hD₁) l₀ j
        rw [canonicalAnnulusProj_dim_one_apply (P.a_nonneg l₀ j) (P.a_le_b l₀ j) hD₁j,
          canonicalAnnulusProj_dim_one_apply (P.a_nonneg l₀ j) (P.a_le_b l₀ j) hu]
        change intervalProj (P.a l₀ j) (P.b l₀ j) 0 -
          intervalProj (P.a l₀ j) (P.b l₀ j) U = -(P.b l₀ j - P.a l₀ j)
        rw [intervalProj_of_le_left (P.a_le_b l₀ j) (P.a_nonneg l₀ j),
          intervalProj_of_right_le (P.b_le_U l₀ j)]
        ring
      rw [hsum, abs_neg, abs_of_nonneg
        (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.a_le_b l₀ j))]
    rw [← hval, userLevelSensitivity_def]
    exact le_csSup (bddAbove_sensitivity_clippedMeanEstimator_dim_one P)
      ⟨D₁, hD₁, D₂, hD₂, userLevelNeighbours_update D₁ l₀ u hne, rfl⟩

/-- Upper bound on the user-level sensitivity of `clippedMeanEstimatorWith` for $d \ge 2$ and any
$\ell_1$-projection selector onto $\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$. -/
lemma l1Norm_clippedMeanEstimatorWith_sub_le_of_two_le {L d : ℕ} [NeZero L]
    {m : Fin L → ℕ} {U : ℝ} (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x))
    {D₁ D₂ : Dataset L d m} (hD₁ : D₁ ∈ ValidDataset L d m U) (hD₂ : D₂ ∈ ValidDataset L d m U)
    (hNbr : UserLevelNeighbours D₁ D₂) :
    l1Norm (clippedMeanEstimatorWith proj D₁ - clippedMeanEstimatorWith proj D₂) ≤
      (2 * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), P.b l j) / (totalSamples m : ℝ) := by
  rw [mem_validDataset_iff] at hD₁ hD₂
  rw [userLevelNeighbours_def] at hNbr
  rcases hNbr with ⟨l₀, _, hEq⟩
  have hsub :
      clippedMeanEstimatorWith proj D₁ - clippedMeanEstimatorWith proj D₂ =
        ((totalSamples m : ℝ)⁻¹) •
          ∑ j : Fin (m l₀), (proj l₀ j (D₁ l₀ j) - proj l₀ j (D₂ l₀ j)) := by
    rw [clippedMeanEstimatorWith_def, clippedMeanEstimatorWith_def, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single l₀]
    · rw [← Finset.sum_sub_distrib]
    · intro l _ hl
      rw [hEq l hl, sub_self]
    · simp
  rw [hsub, l1Norm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m))),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m)))
  calc
    l1Norm (∑ j : Fin (m l₀), (proj l₀ j (D₁ l₀ j) - proj l₀ j (D₂ l₀ j)))
      ≤ ∑ j : Fin (m l₀), l1Norm (proj l₀ j (D₁ l₀ j) - proj l₀ j (D₂ l₀ j)) :=
      l1Norm_sum_le Finset.univ _
    _ ≤ ∑ j : Fin (m l₀), (2 * P.b l₀ j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hm1 := annulus_subset_simplex (P.a_le_b l₀ j)
        (isL1Projection_mem (hproj l₀ j (D₁ l₀ j) (hD₁ l₀ j)))
      have hm2 := annulus_subset_simplex (P.a_le_b l₀ j)
        (isL1Projection_mem (hproj l₀ j (D₂ l₀ j) (hD₂ l₀ j)))
      have htri :
          l1Norm (proj l₀ j (D₁ l₀ j) - proj l₀ j (D₂ l₀ j)) ≤
          l1Norm (proj l₀ j (D₁ l₀ j)) + l1Norm (proj l₀ j (D₂ l₀ j)) := by
        simpa [sub_eq_add_neg, l1Norm_neg] using
          l1Norm_add_le (proj l₀ j (D₁ l₀ j)) (-proj l₀ j (D₂ l₀ j))
      linarith [l1Norm_le_of_mem_simplex hm1, l1Norm_le_of_mem_simplex hm2]
    _ = 2 * ∑ j : Fin (m l₀), P.b l₀ j := by rw [← Finset.mul_sum]
    _ ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun l : Fin L ↦ ∑ j : Fin (m l), P.b l j) :=
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), P.b l j) (Finset.mem_univ l₀))
        (by norm_num)

/-- Boundedness above of the user-level sensitivity set for $d \ge 2$ and any $\ell_1$-projection
selector. -/
lemma bddAbove_sensitivity_clippedMeanEstimatorWith_of_two_le {L d : ℕ} [NeZero L]
    {m : Fin L → ℕ} {U : ℝ} (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x)) :
    BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧
        r = l1Norm (clippedMeanEstimatorWith proj D₁ - clippedMeanEstimatorWith proj D₂)} := by
  refine ⟨(2 * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
    ∑ j : Fin (m l), P.b l j) / (totalSamples m : ℝ), ?_⟩
  rintro _ ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
  exact l1Norm_clippedMeanEstimatorWith_sub_le_of_two_le P hproj hD₁ hD₂ hNbr

/-- Exact user-level sensitivity $\Delta_{\overline{f}}$ for $d \ge 2$ and ANY $\ell_1$-projection
selector `proj` onto $\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$:
$\Delta_{\overline{f}} =
\frac{2 \max_{\ell \le L} \sum_{j \le m_\ell} b_j^{(\ell)}}{\sum_{\ell'\le L} m_{\ell'}}$. -/
theorem userLevelSensitivity_clippedMeanEstimatorWith_of_two_le {L d : ℕ} [NeZero L] [NeZero d]
    (hd : 2 ≤ d) {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U : ℝ} (hU : 0 < U)
    (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x)) :
    userLevelSensitivity U (clippedMeanEstimatorWith proj) =
      (2 * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), P.b l j) / (totalSamples m : ℝ) := by
  classical
  have h0_ne_last : (0 : Fin d) ≠ lastIdx d := zero_ne_lastIdx hd
  have hNonempty :
      {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧
          r = l1Norm (clippedMeanEstimatorWith proj D₁ -
                      clippedMeanEstimatorWith proj D₂)}.Nonempty := by
    let D₁ : Dataset L d m := fun _ _ ↦ singleVec 0 U
    let u : Fin (m 0) → (Fin d → ℝ) := fun _ ↦ singleVec (lastIdx d) U
    let D₂ : Dataset L d m := Function.update D₁ 0 u
    have hne : D₁ 0 ≠ u := by
      intro hEq
      have h0 : D₁ 0 ⟨0, hm 0⟩ 0 = u ⟨0, hm 0⟩ 0 := by rw [hEq]
      simp only [D₁, u, singleVec_apply, ↓reduceIte, h0_ne_last] at h0
      linarith
    have hD₁ : D₁ ∈ ValidDataset L d m U :=
      mem_validDataset_iff.mpr fun _ _ ↦ singleVec_mem_simplex 0 hU.le le_rfl
    have hD₂ : D₂ ∈ ValidDataset L d m U := by
      rw [mem_validDataset_iff]
      intro l j
      dsimp only [D₂]
      by_cases hl : l = 0
      · subst hl
        rw [Function.update_self]
        exact singleVec_mem_simplex (lastIdx d) hU.le le_rfl
      · rw [Function.update_of_ne hl]
        exact singleVec_mem_simplex 0 hU.le le_rfl
    exact ⟨_, D₁, hD₁, D₂, hD₂, userLevelNeighbours_update D₁ 0 u hne, rfl⟩
  apply le_antisymm
  · rw [userLevelSensitivity_def]
    refine csSup_le hNonempty ?_
    rintro _ ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
    exact l1Norm_clippedMeanEstimatorWith_sub_le_of_two_le P hproj hD₁ hD₂ hNbr
  · obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin L ↦ ∑ j : Fin (m l), P.b l j)
    rw [hl₀]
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
      · subst hl
        rw [Function.update_self]
        exact singleVec_mem_simplex (lastIdx d) hU.le le_rfl
      · rw [Function.update_of_ne hl]
        exact singleVec_mem_simplex 0 hU.le le_rfl
    have hval :
        l1Norm (clippedMeanEstimatorWith proj D₁ - clippedMeanEstimatorWith proj D₂) =
          (2 * ∑ j : Fin (m l₀), P.b l₀ j) / (totalSamples m : ℝ) := by
      have hsub :
          clippedMeanEstimatorWith proj D₁ - clippedMeanEstimatorWith proj D₂ =
            ((totalSamples m : ℝ)⁻¹) •
              ∑ j : Fin (m l₀), (proj l₀ j (D₁ l₀ j) - proj l₀ j (D₂ l₀ j)) := by
        rw [clippedMeanEstimatorWith_def, clippedMeanEstimatorWith_def, ← smul_sub,
          ← Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single l₀]
        · rw [← Finset.sum_sub_distrib]
        · intro l _ hl
          dsimp only [D₂]
          rw [Function.update_of_ne hl, sub_self]
        · simp
      rw [hsub, l1Norm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m))),
        div_eq_inv_mul]
      congr 1
      have hterm : ∀ j : Fin (m l₀),
          proj l₀ j (D₁ l₀ j) - proj l₀ j (D₂ l₀ j) =
          singleVec 0 (P.b l₀ j) - singleVec (lastIdx d) (P.b l₀ j) := by
        intro j
        dsimp only [D₁, D₂, u]
        rw [Function.update_self,
          isL1Projection_annulus_singleVec_top (P.a_nonneg l₀ j) (P.a_le_b l₀ j)
            (P.b_le_U l₀ j) hU 0 (hproj l₀ j _ (singleVec_mem_simplex 0 hU.le le_rfl)),
          isL1Projection_annulus_singleVec_top (P.a_nonneg l₀ j) (P.a_le_b l₀ j)
            (P.b_le_U l₀ j) hU (lastIdx d)
            (hproj l₀ j _ (singleVec_mem_simplex (lastIdx d) hU.le le_rfl))]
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
          sub_zero, zero_sub, abs_neg]
        rw [abs_of_nonneg hSb_nonneg]
        ring
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [singleVec_apply, hi.1, hi.2]
    rw [← hval, userLevelSensitivity_def]
    exact le_csSup (bddAbove_sensitivity_clippedMeanEstimatorWith_of_two_le P hproj)
      ⟨D₁, hD₁, D₂, hD₂, userLevelNeighbours_update D₁ l₀ u hne, rfl⟩

/-- Exact user-level sensitivity $\Delta_{\overline{f}}$ of `clippedMeanEstimator` for $d \ge 2$:
$\Delta_{\overline{f}} =
\frac{2 \max_{\ell \le L} \sum_{j \le m_\ell} b_j^{(\ell)}}{\sum_{\ell'\le L} m_{\ell'}}$. -/
theorem userLevelSensitivity_clippedMeanEstimator_of_two_le {L d : ℕ} [NeZero L] [NeZero d]
    (hd : 2 ≤ d) {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U : ℝ} (hU : 0 < U)
    (P : ClippingParams L m U) :
    userLevelSensitivity U (clippedMeanEstimator (d := d) P) =
      (2 * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), P.b l j) / (totalSamples m : ℝ) := by
  rw [clippedMeanEstimator_eq_with]
  exact userLevelSensitivity_clippedMeanEstimatorWith_of_two_le hd hm hU P
    (fun l j _ hx ↦ isL1Projection_canonicalAnnulusProj (P.a_nonneg l j) (P.a_le_b l j) hx)

/-- In dimension $d = 1$, the Laplace noise error of `clippedMeanEstimator` equals
$\eta^{(1)}(\overline{f}) =
\frac{\max_{\ell \le L} \sum_{j \le m_\ell} (b_j^{(\ell)} - a_j^{(\ell)})}{\varepsilon \cdot
\sum_{\ell'\le L} m_{\ell'}}$ (Lemma III.3 `\label{lem:proj3}`). -/
theorem noiseError_clippedMeanEstimator_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) (P : ClippingParams L m U) :
    noiseError U ε (clippedMeanEstimator (d := 1) P) =
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), (P.b l j - P.a l j)) / (ε * (totalSamples m : ℝ)) := by
  have hsens := userLevelSensitivity_clippedMeanEstimator_dim_one hm hU P
  have hnonneg : 0 ≤ userLevelSensitivity U (clippedMeanEstimator (d := 1) P) := by
    rw [hsens]
    refine div_nonneg ?_ (Nat.cast_nonneg (totalSamples m))
    have h0 : (0 : ℝ) ≤ ∑ j : Fin (m 0), (P.b 0 j - P.a 0 j) :=
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.a_le_b 0 j)
    exact h0.trans (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
      (Finset.mem_univ 0))
  rw [noiseError_eq hnonneg hε, hsens, Nat.cast_one, one_mul, div_div,
    mul_comm (totalSamples m : ℝ) ε]

/-- For any $d \ge 2$ and any $\ell_1$-projection selector `proj` onto
$\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$, the Laplace noise error equals
$\eta^{(d)}(\overline{f}) =
\frac{2d \cdot \max_{\ell \le L} \sum_{j \le m_\ell} b_j^{(\ell)}}{\varepsilon \cdot
\sum_{\ell'\le L} m_{\ell'}}$. -/
theorem noiseError_clippedMeanEstimatorWith_of_two_le {L d : ℕ} [NeZero L] [NeZero d]
    (hd : 2 ≤ d) {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x)) :
    noiseError U ε (clippedMeanEstimatorWith proj) =
      (2 * (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), P.b l j) / (ε * (totalSamples m : ℝ)) := by
  have hsens := userLevelSensitivity_clippedMeanEstimatorWith_of_two_le hd hm hU P hproj
  have hnonneg : 0 ≤ userLevelSensitivity U (clippedMeanEstimatorWith proj) := by
    rw [hsens]
    refine div_nonneg (mul_nonneg (by norm_num) ?_) (Nat.cast_nonneg (totalSamples m))
    have h0 : (0 : ℝ) ≤ ∑ j : Fin (m 0), P.b 0 j :=
      Finset.sum_nonneg fun j _ ↦ P.b_nonneg 0 j
    exact h0.trans (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), P.b l j) (Finset.mem_univ 0))
  rw [noiseError_eq hnonneg hε, hsens]
  ring

/-- For any $d \ge 2$, the Laplace noise error of `clippedMeanEstimator` equals
$\eta^{(d)}(\overline{f}) =
\frac{2d \cdot \max_{\ell \le L} \sum_{j \le m_\ell} b_j^{(\ell)}}{\varepsilon \cdot
\sum_{\ell'\le L} m_{\ell'}}$ (Lemma III.3 `\label{lem:proj3}`). -/
theorem noiseError_clippedMeanEstimator_of_two_le {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) :
    noiseError U ε (clippedMeanEstimator (d := d) P) =
      (2 * (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), P.b l j) / (ε * (totalSamples m : ℝ)) := by
  rw [clippedMeanEstimator_eq_with]
  exact noiseError_clippedMeanEstimatorWith_of_two_le hd hm hU hε P
    (fun l j _ hx ↦ isL1Projection_canonicalAnnulusProj (P.a_nonneg l j) (P.a_le_b l j) hx)

/-! ### Proposition III.1: Worst-case error $E_{\overline{f}}^{(d)}$ -/

/-- Universal upper bound on $E_{\overline{f}}^{(d)}$ ($d \ge 2$) for any $\ell_1$-projection
selector `proj` onto $\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$. -/
theorem worstCaseError_clippedMeanEstimatorWith_le_of_two_le {L d : ℕ} [NeZero L] [NeZero d]
    (hd : 2 ≤ d) {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U)
    (hε : 0 < ε) (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x)) :
    worstCaseError U ε (clippedMeanEstimatorWith proj) ≤
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) +
      (2 * (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), P.b l j) / (ε * (totalSamples m : ℝ)) := by
  rw [worstCaseError_def, noiseError_clippedMeanEstimatorWith_of_two_le hd hm hU hε P hproj]
  exact add_le_add_left (biasError_clippedMeanEstimatorWith_le hU.le P hproj) _

/-- For $d \ge 2$, the worst-case error of `clippedMeanEstimator` equals
$E_{\overline{f}}^{(d)} =
\frac{1}{\sum_{\ell'\le L} m_{\ell'}} \sum_{\ell \le L} \sum_{j \le m_\ell}
\max\{a_j^{(\ell)}, U - b_j^{(\ell)}\} +
\frac{2d \cdot \max_{\ell \le L} \sum_{j \le m_\ell} b_j^{(\ell)}}{\varepsilon \cdot
\sum_{\ell'\le L} m_{\ell'}}$ (Proposition III.1 `\label{lem:worst-case}`). -/
theorem worstCaseError_clippedMeanEstimator_of_two_le {L d : ℕ} [NeZero L] [NeZero d]
    (hd : 2 ≤ d) {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U)
    (hε : 0 < ε) (P : ClippingParams L m U) :
    worstCaseError U ε (clippedMeanEstimator (d := d) P) =
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) +
      (2 * (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), P.b l j) / (ε * (totalSamples m : ℝ)) := by
  rw [worstCaseError_def, biasError_clippedMeanEstimator_of_two_le hd hU P,
    noiseError_clippedMeanEstimator_of_two_le hd hm hU hε P]

/-- Exact worst-case error $E_{\overline{f}}^{(1)}$ in dimension $d = 1$:
$E_{\overline{f}}^{(1)} =
\frac{1}{\sum_{\ell'\le L} m_{\ell'}} \max\left\{\sum_{\ell, j} a_j^{(\ell)},\
\sum_{\ell, j} (U - b_j^{(\ell)})\right\} +
\frac{\max_{\ell \le L} \sum_{j \le m_\ell} (b_j^{(\ell)} - a_j^{(\ell)})}{\varepsilon \cdot
\sum_{\ell'\le L} m_{\ell'}}$. -/
theorem worstCaseError_clippedMeanEstimator_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) (P : ClippingParams L m U) :
    worstCaseError U ε (clippedMeanEstimator (d := 1) P) =
      max (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
          (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ) +
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), (P.b l j - P.a l j)) / (ε * (totalSamples m : ℝ)) := by
  rw [worstCaseError_def, biasError_clippedMeanEstimator_dim_one hU.le P,
    noiseError_clippedMeanEstimator_dim_one hm hU hε P]

/-- Sum-of-maxima upper bound expression for $E_{\overline{f}}^{(1)}$ in dimension $d = 1$. -/
noncomputable def paperWorstCaseErrorDimOne {L : ℕ} [NeZero L] {m : Fin L → ℕ} (U ε : ℝ)
    (P : ClippingParams L m U) : ℝ :=
  (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) +
  (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
    ∑ j : Fin (m l), (P.b l j - P.a l j)) / (ε * (totalSamples m : ℝ))

/-- Unfolding formula for `paperWorstCaseErrorDimOne`. -/
lemma paperWorstCaseErrorDimOne_def {L : ℕ} [NeZero L] {m : Fin L → ℕ} (U ε : ℝ)
    (P : ClippingParams L m U) :
    paperWorstCaseErrorDimOne U ε P =
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) +
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), (P.b l j - P.a l j)) / (ε * (totalSamples m : ℝ)) := by
  unfold paperWorstCaseErrorDimOne; rfl

/-- In dimension $d = 1$, the exact worst-case error is always bounded above by
`paperWorstCaseErrorDimOne`. -/
theorem worstCaseError_clippedMeanEstimator_dim_one_le {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) (P : ClippingParams L m U) :
    worstCaseError U ε (clippedMeanEstimator (d := 1) P) ≤ paperWorstCaseErrorDimOne U ε P := by
  rw [worstCaseError_def, paperWorstCaseErrorDimOne_def,
    noiseError_clippedMeanEstimator_dim_one hm hU hε P]
  exact add_le_add_left (biasError_clippedMeanEstimator_dim_one_le hU.le P) _

/-- When $a_j^{(\ell)} + b_j^{(\ell)} = U$ for all $\ell \in [L]$ and $j \in [m_\ell]$, the exact
$d = 1$ worst-case error equals `paperWorstCaseErrorDimOne`. -/
theorem worstCaseError_clippedMeanEstimator_dim_one_eq_of_symmetric {L : ℕ} [NeZero L]
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) (hsym : ∀ l j, P.a l j + P.b l j = U) :
    worstCaseError U ε (clippedMeanEstimator (d := 1) P) = paperWorstCaseErrorDimOne U ε P := by
  rw [worstCaseError_def, paperWorstCaseErrorDimOne_def,
    biasError_clippedMeanEstimator_dim_one_eq_of_symmetric hU.le P hsym,
    noiseError_clippedMeanEstimator_dim_one hm hU hε P]

/-- In dimension $d = 1$, every $\ell_1$-projection selector onto $\mathsf{A}_{a_j^{(\ell)},
b_j^{(\ell)}}$ incurs the exact same worst-case error as `clippedMeanEstimator (d := 1) P`. -/
theorem worstCaseError_clippedMeanEstimatorWith_dim_one_eq {L : ℕ} {m : Fin L → ℕ} {U ε : ℝ}
    (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex 1 U →
      IsL1Projection (annulus 1 (P.a l j) (P.b l j)) x (proj l j x)) :
    worstCaseError U ε (clippedMeanEstimatorWith proj) =
      worstCaseError U ε (clippedMeanEstimator (d := 1) P) := by
  have heq : ∀ D ∈ ValidDataset L 1 m U,
      clippedMeanEstimatorWith proj D = clippedMeanEstimator (d := 1) P D :=
    fun _ hD ↦ clippedMeanEstimatorWith_dim_one_eq P hproj hD
  have hbias : biasError U (clippedMeanEstimatorWith proj) =
      biasError U (clippedMeanEstimator (d := 1) P) := by
    rw [biasError_def, biasError_def]
    congr 1
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨D, hD, rfl⟩; exact ⟨D, hD, by rw [heq D hD]⟩
    · rintro ⟨D, hD, rfl⟩; exact ⟨D, hD, by rw [heq D hD]⟩
  have hsens : userLevelSensitivity U (clippedMeanEstimatorWith proj) =
      userLevelSensitivity U (clippedMeanEstimator (d := 1) P) := by
    rw [userLevelSensitivity_def, userLevelSensitivity_def]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
      exact ⟨D₁, hD₁, D₂, hD₂, hNbr, by rw [heq D₁ hD₁, heq D₂ hD₂]⟩
    · rintro ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
      exact ⟨D₁, hD₁, D₂, hD₂, hNbr, by rw [heq D₁ hD₁, heq D₂ hD₂]⟩
  rw [worstCaseError_def, worstCaseError_def, hbias, noiseError_def, noiseError_def, hsens]

/-- Counterexample in dimension $d = 1$ to the literal equality in Proposition III.1
(`\label{lem:worst-case}`, `bounding.tex:74-76`): with $L = 2$ users contributing
$m_1 = m_2 = 1$ sample in $[0, 2]$ ($U = 2$), $\varepsilon = 1$, $a_1^{(1)} = b_1^{(1)} = 2$,
and $a_1^{(2)} = b_1^{(2)} = 0$, the exact worst-case error is $E_{\overline{f}}^{(1)} = 1$,
whereas the paper's sum-of-maxima expression `paperWorstCaseErrorDimOne` equals $2$. -/
theorem errata_prop_worst_case_d_eq_one_counterexample :
    ∃ (U ε : ℝ) (P : ClippingParams 2 (fun _ ↦ 1) U),
      0 < U ∧ 0 < ε ∧
      worstCaseError U ε (clippedMeanEstimator (d := 1) P) = 1 ∧
      paperWorstCaseErrorDimOne U ε P = 2 ∧
      worstCaseError U ε (clippedMeanEstimator (d := 1) P) ≠
        paperWorstCaseErrorDimOne U ε P := by
  let P : ClippingParams 2 (fun _ ↦ 1) 2 :=
    { a := fun l _ ↦ if l = 0 then 2 else 0
      b := fun l _ ↦ if l = 0 then 2 else 0
      a_nonneg := fun l _ ↦ by fin_cases l <;> norm_num
      a_le_b := fun l _ ↦ by fin_cases l <;> norm_num
      b_le_U := fun l _ ↦ by fin_cases l <;> norm_num }
  have hm : ∀ l : Fin 2, 0 < (fun _ : Fin 2 ↦ 1) l := fun _ ↦ Nat.one_pos
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦
      ∑ j : Fin 1, (P.b l j - P.a l j)) = 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun l _ ↦ by fin_cases l <;> simp [P]
    · exact (by simp [P] : (0 : ℝ) ≤ ∑ j : Fin 1, (P.b 0 j - P.a 0 j)).trans
        (Finset.le_sup' (fun l : Fin 2 ↦ ∑ j : Fin 1, (P.b l j - P.a l j)) (Finset.mem_univ 0))
  have herr : worstCaseError 2 1 (clippedMeanEstimator (d := 1) P) = 1 := by
    rw [worstCaseError_clippedMeanEstimator_dim_one hm (by norm_num) (by norm_num) P, hsup]
    simp only [P, totalSamples_def, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  have hpaper : paperWorstCaseErrorDimOne 2 1 P = 2 := by
    rw [paperWorstCaseErrorDimOne_def, hsup]
    simp only [P, totalSamples_def, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  exact ⟨2, 1, P, by norm_num, by norm_num, herr, hpaper, by rw [herr, hpaper]; norm_num⟩

end Papers.arxiv_2502_04749
