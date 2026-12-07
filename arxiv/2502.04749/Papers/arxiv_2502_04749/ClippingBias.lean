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

public import Papers.arxiv_2502_04749.PrivacyAndError
public import Papers.arxiv_2502_04749.Projection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clipped Mean Estimators and Worst-Case Bias (Lemma III.2)

This module formalizes the class $\mathsf{B}$ of annulus-clipping estimators and Lemma III.2 of
V. Arvind Rameshwar and Anshoo Tandon,
*Bounding User Contributions for User-Level Differentially Private Mean Estimation*
(`arXiv:2502.04749v5`, `bounding.tex:3-7, 92-111`):

1. **Class $\mathsf{B}$ of clipping estimators**:
   - clipping radii $\{a_j^{(\ell)}, b_j^{(\ell)}\}$ with $0 \le a_j^{(\ell)} \le b_j^{(\ell)}
     \le U$ (`ClippingParams`);
   - annulus-clipped sample-mean estimator `clippedMeanEstimator` (using `canonicalAnnulusProj`)
     and general $\ell_1$-projection selection `clippedMeanEstimatorWith`.
2. **Worst-case bias $\beta^{(d)}(\overline{f})$** (Lemma III.2 `\label{lem:proj2}`):
   - universal upper bound on $\beta^{(d)}(\overline{f})$ for every $\ell_1$-projection selector
     onto $\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$ (`biasError_clippedMeanEstimatorWith_le`);
   - for $d \ge 2$, exact equality $\beta^{(d)}(\overline{f}) = \frac{1}{\sum_{\ell'} m_{\ell'}}
     \sum_{\ell, j} \max\{a_j^{(\ell)}, U - b_j^{(\ell)}\}$
     (`biasError_clippedMeanEstimator_of_two_le`, proved for `clippedMeanEstimator` and more
     generally for any vertex-breaking selector at $\mathbf{0}$ in
     `biasError_clippedMeanEstimatorWith_of_two_le_of_vertex`);
   - for $d = 1$, exact characterization $\beta^{(1)}(\overline{f}) =
     \frac{1}{\sum_{\ell'} m_{\ell'}} \max\{\sum_{\ell, j} a_j^{(\ell)},
     \sum_{\ell, j} (U - b_j^{(\ell)})\}$ (`biasError_clippedMeanEstimator_dim_one`), the upper
     bound $\le \frac{1}{\sum_{\ell'} m_{\ell'}} \sum_{\ell, j} \max\{a_j^{(\ell)},
     U - b_j^{(\ell)}\}$ (`biasError_clippedMeanEstimator_dim_one_le`), equality under
     $a_j^{(\ell)} + b_j^{(\ell)} = U$
     (`biasError_clippedMeanEstimator_dim_one_eq_of_symmetric`), and an explicit counterexample
     `errata_lem_proj2_d_eq_one_counterexample` when $a_j^{(\ell)} + b_j^{(\ell)} - U$ changes
     sign across samples.

## Main declarations

- `Papers.arxiv_2502_04749.ClippingParams`
- `Papers.arxiv_2502_04749.clippedMeanEstimator`,
  `Papers.arxiv_2502_04749.clippedMeanEstimatorWith`
- `Papers.arxiv_2502_04749.l1Norm_sampleMean_sub_clippedMeanEstimator`
- `Papers.arxiv_2502_04749.clippedMeanEstimatorWith_dim_one_eq`,
  `Papers.arxiv_2502_04749.biasError_clippedMeanEstimatorWith_le`,
  `Papers.arxiv_2502_04749.biasError_clippedMeanEstimatorWith_ge_sum_sub_b`,
  `Papers.arxiv_2502_04749.biasError_clippedMeanEstimator_of_two_le`
- `Papers.arxiv_2502_04749.biasError_clippedMeanEstimator_dim_one`,
  `Papers.arxiv_2502_04749.biasError_clippedMeanEstimator_dim_one_le`,
  `Papers.arxiv_2502_04749.biasError_clippedMeanEstimator_dim_one_eq_of_symmetric`
- `Papers.arxiv_2502_04749.errata_lem_proj2_d_eq_one_counterexample`

## Source correspondence

- `bounding.tex:3-7`: `ClippingParams`, `clippedMeanEstimator`, `clippedMeanEstimatorWith`.
- `bounding.tex:92-111` (Lemma III.2 `\label{lem:proj2}`):
  `l1Norm_sampleMean_sub_clippedMeanEstimator`, `biasError_clippedMeanEstimatorWith_le`,
  `biasError_clippedMeanEstimator_of_two_le`, `biasError_clippedMeanEstimator_dim_one`,
  `biasError_clippedMeanEstimator_dim_one_le`,
  `biasError_clippedMeanEstimator_dim_one_eq_of_symmetric`,
  `errata_lem_proj2_d_eq_one_counterexample`.

## Formalization Notes

- In Lemma III.2 (`\label{lem:proj2}`, `bounding.tex:94-106`), for $d = 1$, signed per-sample
  clipping errors $x_j^{(\ell)} - \Pi_{[a_j^{(\ell)}, b_j^{(\ell)}]}(x_j^{(\ell)}) \in
  [-a_j^{(\ell)}, U - b_j^{(\ell)}]$ can cancel in the sum when $a_j^{(\ell)} + b_j^{(\ell)} - U$
  changes sign across samples (`errata_lem_proj2_d_eq_one_counterexample`). The exact $d = 1$
  bias is `biasError_clippedMeanEstimator_dim_one`, which agrees with the paper's sum-of-maxima
  formula on the symmetric family $a_j^{(\ell)} + b_j^{(\ell)} = U$
  (`biasError_clippedMeanEstimator_dim_one_eq_of_symmetric`) used in Lemma III.4 and Theorem III.1.
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2502_04749

/-- Clipped sample-mean estimator parameterized by a general per-sample projection map `proj`. -/
noncomputable def clippedMeanEstimatorWith {L d : ℕ} {m : Fin L → ℕ}
    (proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ))
    (D : Dataset L d m) : Fin d → ℝ :=
  ((totalSamples m : ℝ)⁻¹) • ∑ l : Fin L, ∑ j : Fin (m l), proj l j (D l j)

/-- Unfolding formula for `clippedMeanEstimatorWith`. -/
lemma clippedMeanEstimatorWith_def {L d : ℕ} {m : Fin L → ℕ}
    (proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ))
    (D : Dataset L d m) :
    clippedMeanEstimatorWith proj D =
      ((totalSamples m : ℝ)⁻¹) • ∑ l : Fin L, ∑ j : Fin (m l), proj l j (D l j) := by
  unfold clippedMeanEstimatorWith; rfl

/-- The canonical clipped sample-mean estimator
$\overline{f}_{\{a_j^{(\ell)}, b_j^{(\ell)}\}}(\mathcal{D}) :=
\frac{1}{\sum_{\ell'=1}^L m_{\ell'}} \sum_{\ell=1}^L \sum_{j=1}^{m_\ell}
\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}(\mathbf{x}_j^{(\ell)})$ (`bounding.tex:4-6`). -/
noncomputable def clippedMeanEstimator {L d : ℕ} [NeZero d] {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) (D : Dataset L d m) : Fin d → ℝ :=
  clippedMeanEstimatorWith (fun l j ↦ canonicalAnnulusProj (P.a l j) (P.b l j)) D

/-- Unfolding formula for `clippedMeanEstimator`. -/
lemma clippedMeanEstimator_def {L d : ℕ} [NeZero d] {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) (D : Dataset L d m) :
    clippedMeanEstimator P D =
      ((totalSamples m : ℝ)⁻¹) •
        ∑ l : Fin L, ∑ j : Fin (m l), canonicalAnnulusProj (P.a l j) (P.b l j) (D l j) := by
  unfold clippedMeanEstimator clippedMeanEstimatorWith; rfl

/-- Function-level equality between `clippedMeanEstimator` and `clippedMeanEstimatorWith`. -/
lemma clippedMeanEstimator_eq_with {L d : ℕ} [NeZero d] {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) :
    clippedMeanEstimator (d := d) P =
      clippedMeanEstimatorWith (fun l j ↦ canonicalAnnulusProj (P.a l j) (P.b l j)) := by
  ext D
  rw [clippedMeanEstimator_def, clippedMeanEstimatorWith_def]

/-- Difference identity `\label{eq:cliphelp}` (`bounding.tex:104`) for any projection map `proj`. -/
lemma l1Norm_sampleMean_sub_clippedMeanEstimatorWith {L d : ℕ} {m : Fin L → ℕ}
    (proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)) (D : Dataset L d m) :
    l1Norm (sampleMean m D - clippedMeanEstimatorWith proj D) =
      ((totalSamples m : ℝ)⁻¹) *
        l1Norm (∑ l : Fin L, ∑ j : Fin (m l), (D l j - proj l j (D l j))) := by
  have hsub :
      sampleMean m D - clippedMeanEstimatorWith proj D =
        ((totalSamples m : ℝ)⁻¹) •
          ∑ l : Fin L, ∑ j : Fin (m l), (D l j - proj l j (D l j)) := by
    rw [sampleMean_def, clippedMeanEstimatorWith_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  rw [hsub, l1Norm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m)))]

/-- For any dataset $\mathcal{D}$,
$\lVert f(\mathcal{D}) - \overline{f}(\mathcal{D})\rVert_1 =
\frac{1}{\sum_{\ell'\le L} m_{\ell'}} \left\lVert \sum_{\ell \le L} \sum_{j \le m_\ell}
\left(\mathbf{x}_j^{(\ell)} -
\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}(\mathbf{x}_j^{(\ell)})\right)\right\rVert_1$. -/
theorem l1Norm_sampleMean_sub_clippedMeanEstimator {L d : ℕ} [NeZero d] {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) (D : Dataset L d m) :
    l1Norm (sampleMean m D - clippedMeanEstimator P D) =
      ((totalSamples m : ℝ)⁻¹) *
        l1Norm (∑ l : Fin L, ∑ j : Fin (m l),
          (D l j - canonicalAnnulusProj (P.a l j) (P.b l j) (D l j))) :=
  l1Norm_sampleMean_sub_clippedMeanEstimatorWith _ D

/-- Pointwise upper bound on $\lVert f(\mathcal{D}) - \overline{f}(\mathcal{D})\rVert_1$ for any
$\ell_1$-projection selector onto $\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$. -/
lemma l1Norm_sampleMean_sub_clippedMeanEstimatorWith_le {L d : ℕ} [NeZero d] {m : Fin L → ℕ}
    {U : ℝ} (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x))
    {D : Dataset L d m} (hD : D ∈ ValidDataset L d m U) :
    l1Norm (sampleMean m D - clippedMeanEstimatorWith proj D) ≤
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) := by
  rw [mem_validDataset_iff] at hD
  rw [l1Norm_sampleMean_sub_clippedMeanEstimatorWith, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m)))
  calc
    l1Norm (∑ l : Fin L, ∑ j : Fin (m l), (D l j - proj l j (D l j)))
      ≤ ∑ l : Fin L, l1Norm (∑ j : Fin (m l), (D l j - proj l j (D l j))) :=
      l1Norm_sum_le Finset.univ _
    _ ≤ ∑ l : Fin L, ∑ j : Fin (m l), l1Norm (D l j - proj l j (D l j)) :=
      Finset.sum_le_sum fun l _ ↦ l1Norm_sum_le Finset.univ _
    _ ≤ ∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j) := by
      refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [l1Norm_sub_eq_of_isL1Projection_annulus (P.a_nonneg l j) (P.a_le_b l j) (hD l j)
        (hproj l j (D l j) (hD l j))]
      have hx_nonneg : 0 ≤ l1Norm (D l j) := l1Norm_nonneg (D l j)
      have hx_le : l1Norm (D l j) ≤ U := l1Norm_le_of_mem_simplex (hD l j)
      exact max_le
        ((sub_le_self (P.a l j) hx_nonneg).trans (le_max_left (P.a l j) (U - P.b l j)))
        (max_le ((P.a_nonneg l j).trans (le_max_left (P.a l j) (U - P.b l j)))
          ((sub_le_sub_right hx_le (P.b l j)).trans (le_max_right (P.a l j) (U - P.b l j))))

/-- For every dimension $d \ge 1$ and every dataset $\mathcal{D} \in \mathsf{D}$,
$\lVert f(\mathcal{D}) - \overline{f}(\mathcal{D})\rVert_1 \le
\frac{1}{\sum_{\ell'\le L} m_{\ell'}} \sum_{\ell \le L} \sum_{j \le m_\ell}
\max\{a_j^{(\ell)}, U - b_j^{(\ell)}\}$. -/
theorem l1Norm_sampleMean_sub_clippedMeanEstimator_le {L d : ℕ} [NeZero d] {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) {D : Dataset L d m} (hD : D ∈ ValidDataset L d m U) :
    l1Norm (sampleMean m D - clippedMeanEstimator P D) ≤
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) :=
  l1Norm_sampleMean_sub_clippedMeanEstimatorWith_le P
    (fun l j _ hx ↦ isL1Projection_canonicalAnnulusProj (P.a_nonneg l j) (P.a_le_b l j) hx) hD

/-- Boundedness above of the bias error set for any `clippedMeanEstimator`. -/
lemma bddAbove_biasError_clippedMeanEstimator {L d : ℕ} [NeZero d] {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) :
    BddAbove ((fun D ↦ l1Norm (sampleMean m D - clippedMeanEstimator P D)) ''
      ValidDataset L d m U) := by
  refine ⟨(∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ), ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  exact l1Norm_sampleMean_sub_clippedMeanEstimator_le P hD

/-- Universal upper bound on $\beta^{(d)}(\overline{f})$ for every $\ell_1$-projection selector onto
$\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$. -/
theorem biasError_clippedMeanEstimatorWith_le {L d : ℕ} [NeZero d] {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x)) :
    biasError U (clippedMeanEstimatorWith proj) ≤
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) := by
  rw [biasError_def]
  refine csSup_le (Set.Nonempty.image _ (validDataset_nonempty hU)) ?_
  rintro _ ⟨D, hD, rfl⟩
  exact l1Norm_sampleMean_sub_clippedMeanEstimatorWith_le P hproj hD

/-- For $d \ge 2$ and any $\ell_1$-projection selector `proj` that maps $\mathbf{0}$ to a vertex
`singleVec (lastIdx d) (P.a l j)` of $\delta_{a_j^{(\ell)}}$, the worst-case bias equals
$\beta^{(d)}(\overline{f}) = \frac{1}{\sum_{\ell'\le L} m_{\ell'}} \sum_{\ell \le L}
\sum_{j \le m_\ell} \max\{a_j^{(\ell)}, U - b_j^{(\ell)}\}$. -/
theorem biasError_clippedMeanEstimatorWith_of_two_le_of_vertex {L d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} {U : ℝ} (hU : 0 < U) (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x))
    (hzero : ∀ l j, proj l j 0 = singleVec (lastIdx d) (P.a l j)) :
    biasError U (clippedMeanEstimatorWith proj) =
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) := by
  have h0_ne_last : (0 : Fin d) ≠ lastIdx d := zero_ne_lastIdx hd
  have hBdd :
      BddAbove ((fun D ↦ l1Norm (sampleMean m D - clippedMeanEstimatorWith proj D)) ''
        ValidDataset L d m U) := by
    refine ⟨(∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ),
      ?_⟩
    rintro _ ⟨D, hD, rfl⟩
    exact l1Norm_sampleMean_sub_clippedMeanEstimatorWith_le P hproj hD
  apply le_antisymm
  · exact biasError_clippedMeanEstimatorWith_le hU.le P hproj
  · let Dstar : Dataset L d m := fun l j ↦
      if U - P.b l j ≤ P.a l j then (0 : Fin d → ℝ) else singleVec 0 U
    have hDstar : Dstar ∈ ValidDataset L d m U := by
      rw [mem_validDataset_iff]
      intro l j
      dsimp only [Dstar]
      split_ifs
      · exact zero_mem_simplex hU.le
      · exact singleVec_mem_simplex 0 hU.le le_rfl
    have hyU_eq : ∀ l j, proj l j (singleVec 0 U) = singleVec 0 (P.b l j) :=
      fun l j ↦ isL1Projection_annulus_singleVec_top (P.a_nonneg l j) (P.a_le_b l j)
        (P.b_le_U l j) hU 0 (hproj l j (singleVec 0 U) (singleVec_mem_simplex 0 hU.le le_rfl))
    have hdiff : ∀ l j,
        Dstar l j - proj l j (Dstar l j) =
          if U - P.b l j ≤ P.a l j then
            -singleVec (lastIdx d) (P.a l j)
          else
            singleVec 0 (U - P.b l j) := by
      intro l j
      dsimp only [Dstar]
      split_ifs with hle
      · rw [hzero l j, zero_sub]
      · rw [hyU_eq l j]
        ext i
        simp only [Pi.sub_apply, singleVec_apply]
        split_ifs <;> ring
    have hl1_sum :
        l1Norm (∑ l : Fin L, ∑ j : Fin (m l), (Dstar l j - proj l j (Dstar l j))) =
        ∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j) := by
      simp_rw [hdiff]
      let S_a : ℝ := ∑ l : Fin L, ∑ j : Fin (m l),
        if U - P.b l j ≤ P.a l j then P.a l j else 0
      let S_b : ℝ := ∑ l : Fin L, ∑ j : Fin (m l),
        if U - P.b l j ≤ P.a l j then 0 else (U - P.b l j)
      have hSa_nonneg : 0 ≤ S_a :=
        Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ by
          split_ifs
          · exact P.a_nonneg l j
          · exact le_rfl
      have hSb_nonneg : 0 ≤ S_b :=
        Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ by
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
          sub_zero, zero_sub, abs_neg]
        rw [abs_of_nonneg hSb_nonneg, abs_of_nonneg hSa_nonneg]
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
    have hval :
        l1Norm (sampleMean m Dstar - clippedMeanEstimatorWith proj Dstar) =
          (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) := by
      rw [l1Norm_sampleMean_sub_clippedMeanEstimatorWith, hl1_sum, div_eq_inv_mul]
    rw [← hval, biasError_def]
    exact le_csSup hBdd ⟨Dstar, hDstar, rfl⟩

/-- For $d \ge 2$, the worst-case bias of `clippedMeanEstimator` equals
$\beta^{(d)}(\overline{f}) = \frac{1}{\sum_{\ell'\le L} m_{\ell'}} \sum_{\ell \le L}
\sum_{j \le m_\ell} \max\{a_j^{(\ell)}, U - b_j^{(\ell)}\}$ (Lemma III.2 `\label{lem:proj2}`). -/
theorem biasError_clippedMeanEstimator_of_two_le {L d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} {U : ℝ} (hU : 0 < U) (P : ClippingParams L m U) :
    biasError U (clippedMeanEstimator (d := d) P) =
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) :=
  biasError_clippedMeanEstimatorWith_of_two_le_of_vertex hd hU P
    (fun l j _ hx ↦ isL1Projection_canonicalAnnulusProj (P.a_nonneg l j) (P.a_le_b l j) hx)
    (fun l j ↦ canonicalAnnulusProj_zero (P.a_nonneg l j) (P.a_le_b l j))

/-- Exact worst-case bias in dimension $d = 1$: for any valid `ClippingParams`,
$\beta^{(1)}(\overline{f}) = \frac{1}{\sum_{\ell'\le L} m_{\ell'}}
\max\left\{\sum_{\ell \le L} \sum_{j \le m_\ell} a_j^{(\ell)},\
\sum_{\ell \le L} \sum_{j \le m_\ell} (U - b_j^{(\ell)})\right\}$. -/
theorem biasError_clippedMeanEstimator_dim_one {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (P : ClippingParams L m U) :
    biasError U (clippedMeanEstimator (d := 1) P) =
      max (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
          (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ) := by
  have hpoint : ∀ D ∈ ValidDataset L 1 m U,
      l1Norm (sampleMean m D - clippedMeanEstimator (d := 1) P D) =
        |∑ l : Fin L, ∑ j : Fin (m l),
          (D l j 0 - intervalProj (P.a l j) (P.b l j) (D l j 0))| / (totalSamples m : ℝ) := by
    intro D hD
    rw [mem_validDataset_iff] at hD
    rw [l1Norm_sampleMean_sub_clippedMeanEstimator, div_eq_inv_mul]
    congr 1
    simp only [l1Norm_def, Fin.sum_univ_one, Finset.sum_apply, Pi.sub_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [canonicalAnnulusProj_dim_one_apply (P.a_nonneg l j) (P.a_le_b l j) (hD l j)]
  apply le_antisymm
  · rw [biasError_def]
    refine csSup_le (Set.Nonempty.image _ (validDataset_nonempty hU)) ?_
    rintro _ ⟨D, hD, rfl⟩
    dsimp only
    rw [hpoint D hD]
    rw [mem_validDataset_iff] at hD
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (totalSamples m))
    have hsum_mem :
        (∑ l : Fin L, ∑ j : Fin (m l),
          (D l j 0 - intervalProj (P.a l j) (P.b l j) (D l j 0))) ∈
        Icc (-(∑ l : Fin L, ∑ j : Fin (m l), P.a l j))
            (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) := by
      rw [mem_Icc, ← Finset.sum_neg_distrib]
      constructor
      · refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hx0 : D l j 0 ∈ Icc 0 U :=
          ⟨simplex_nonneg (hD l j) 0, by simpa [Fin.sum_univ_one] using simplex_sum_le (hD l j)⟩
        exact (sub_intervalProj_mem_Icc (P.a_nonneg l j) (P.a_le_b l j) (P.b_le_U l j) hx0).1
      · refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hx0 : D l j 0 ∈ Icc 0 U :=
          ⟨simplex_nonneg (hD l j) 0, by simpa [Fin.sum_univ_one] using simplex_sum_le (hD l j)⟩
        exact (sub_intervalProj_mem_Icc (P.a_nonneg l j) (P.a_le_b l j) (P.b_le_U l j) hx0).2
    rw [abs_le]
    exact ⟨by linarith [le_max_left (∑ l, ∑ j, P.a l j) (∑ l, ∑ j, (U - P.b l j)), hsum_mem.1],
      by linarith [le_max_right (∑ l, ∑ j, P.a l j) (∑ l, ∑ j, (U - P.b l j)), hsum_mem.2]⟩
  · rcases max_cases (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
        (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax]
      let D0 : Dataset L 1 m := 0
      have hD0 : D0 ∈ ValidDataset L 1 m U := zero_mem_validDataset hU
      have hval0 :
          l1Norm (sampleMean m D0 - clippedMeanEstimator (d := 1) P D0) =
            (∑ l : Fin L, ∑ j : Fin (m l), P.a l j) / (totalSamples m : ℝ) := by
        rw [hpoint D0 hD0]
        congr 1
        have hsum0 :
            (∑ l : Fin L, ∑ j : Fin (m l),
              ((D0 l j 0 : ℝ) - intervalProj (P.a l j) (P.b l j) (D0 l j 0))) =
            -(∑ l : Fin L, ∑ j : Fin (m l), P.a l j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (0 : ℝ) - intervalProj (P.a l j) (P.b l j) 0 = -P.a l j
          rw [intervalProj_of_le_left (P.a_le_b l j) (P.a_nonneg l j), zero_sub]
        rw [hsum0, abs_neg,
          abs_of_nonneg (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ P.a_nonneg l j)]
      rw [← hval0, biasError_def]
      exact le_csSup (bddAbove_biasError_clippedMeanEstimator P) ⟨D0, hD0, rfl⟩
    · rw [hmax]
      let DU : Dataset L 1 m := fun _ _ _ ↦ U
      have hDU : DU ∈ ValidDataset L 1 m U :=
        mem_validDataset_iff.mpr fun _ _ ↦ mem_simplex_mk (fun _ ↦ hU) (by dsimp only [DU]; simp)
      have hvalU :
          l1Norm (sampleMean m DU - clippedMeanEstimator (d := 1) P DU) =
            (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ) := by
        rw [hpoint DU hDU]
        congr 1
        have hsumU :
            (∑ l : Fin L, ∑ j : Fin (m l),
              ((DU l j 0 : ℝ) - intervalProj (P.a l j) (P.b l j) (DU l j 0))) =
            ∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          change U - intervalProj (P.a l j) (P.b l j) U = U - P.b l j
          rw [intervalProj_of_right_le (P.b_le_U l j)]
        rw [hsumU, abs_of_nonneg
          (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.b_le_U l j))]
      rw [← hvalU, biasError_def]
      exact le_csSup (bddAbove_biasError_clippedMeanEstimator P) ⟨DU, hDU, rfl⟩

/-- Upper bound for $d = 1$: the worst-case bias $\beta^{(1)}(\overline{f})$ is always at most
$\frac{1}{\sum_{\ell'\le L} m_{\ell'}} \sum_{\ell \le L} \sum_{j \le m_\ell}
\max\{a_j^{(\ell)}, U - b_j^{(\ell)}\}$. -/
theorem biasError_clippedMeanEstimator_dim_one_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (P : ClippingParams L m U) :
    biasError U (clippedMeanEstimator (d := 1) P) ≤
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) := by
  rw [biasError_def]
  refine csSup_le (Set.Nonempty.image _ (validDataset_nonempty hU)) ?_
  rintro _ ⟨D, hD, rfl⟩
  exact l1Norm_sampleMean_sub_clippedMeanEstimator_le P hD

/-- When $a_j^{(\ell)} + b_j^{(\ell)} = U$ for all $\ell \in [L]$ and $j \in [m_\ell]$, the
$d = 1$ worst-case bias $\beta^{(1)}(\overline{f})$ equals
$\frac{1}{\sum_{\ell'\le L} m_{\ell'}} \sum_{\ell \le L} \sum_{j \le m_\ell}
\max\{a_j^{(\ell)}, U - b_j^{(\ell)}\}$. -/
theorem biasError_clippedMeanEstimator_dim_one_eq_of_symmetric {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (P : ClippingParams L m U) (hsym : ∀ l j, P.a l j + P.b l j = U) :
    biasError U (clippedMeanEstimator (d := 1) P) =
      (∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ) := by
  rw [biasError_clippedMeanEstimator_dim_one hU P]
  have hEq : ∀ l j, U - P.b l j = P.a l j := fun l j ↦ by linarith [hsym l j]
  simp_rw [hEq, max_self]

/-- Counterexample in dimension $d = 1$ when $a_j^{(\ell)} + b_j^{(\ell)} - U$ changes sign across
samples: with $L = 2$ users contributing $m_1 = m_2 = 1$ sample in $[0, 2]$ ($U = 2$),
$a_1^{(1)} = b_1^{(1)} = 2$, and $a_1^{(2)} = b_1^{(2)} = 0$, the exact worst-case bias is
$\beta^{(1)}(\overline{f}) = 1$, whereas the sum of per-sample maxima divided by
$\sum_{\ell'} m_{\ell'}$ equals $2$. -/
theorem errata_lem_proj2_d_eq_one_counterexample :
    ∃ (U : ℝ) (P : ClippingParams 2 (fun _ ↦ 1) U),
      0 < U ∧
      biasError U (clippedMeanEstimator (d := 1) P) = 1 ∧
      (∑ l : Fin 2, ∑ j : Fin 1, max (P.a l j) (U - P.b l j)) /
        (totalSamples (fun _ : Fin 2 ↦ 1) : ℝ) = 2 ∧
      biasError U (clippedMeanEstimator (d := 1) P) ≠
        (∑ l : Fin 2, ∑ j : Fin 1, max (P.a l j) (U - P.b l j)) /
          (totalSamples (fun _ : Fin 2 ↦ 1) : ℝ) := by
  let P : ClippingParams 2 (fun _ ↦ 1) 2 :=
    { a := fun l _ ↦ if l = 0 then 2 else 0
      b := fun l _ ↦ if l = 0 then 2 else 0
      a_nonneg := fun l _ ↦ by fin_cases l <;> norm_num
      a_le_b := fun l _ ↦ by fin_cases l <;> norm_num
      b_le_U := fun l _ ↦ by fin_cases l <;> norm_num }
  have hbias : biasError 2 (clippedMeanEstimator (d := 1) P) = 1 := by
    rw [biasError_clippedMeanEstimator_dim_one (by norm_num) P]
    simp only [P, totalSamples_def, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  have hsum :
      (∑ l : Fin 2, ∑ j : Fin 1, max (P.a l j) (2 - P.b l j)) /
        (totalSamples (fun _ : Fin 2 ↦ 1) : ℝ) = 2 := by
    simp only [P, totalSamples_def, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  exact ⟨2, P, by norm_num, hbias, hsum, by rw [hbias, hsum]; norm_num⟩

/-- In dimension $d = 1$, every $\ell_1$-projection selector onto $\mathsf{A}_{a_j^{(\ell)},
b_j^{(\ell)}}$ yields the same clipped mean estimator as `clippedMeanEstimator (d := 1) P` on
every valid dataset in `ValidDataset L 1 m U`. -/
theorem clippedMeanEstimatorWith_dim_one_eq {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex 1 U →
      IsL1Projection (annulus 1 (P.a l j) (P.b l j)) x (proj l j x))
    {D : Dataset L 1 m} (hD : D ∈ ValidDataset L 1 m U) :
    clippedMeanEstimatorWith proj D = clippedMeanEstimator (d := 1) P D := by
  rw [mem_validDataset_iff] at hD
  rw [clippedMeanEstimatorWith_def, clippedMeanEstimator_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (isL1Projection_annulus_dim_one_iff (P.a_nonneg l j) (P.a_le_b l j) (hD l j)).mp
    (hproj l j (D l j) (hD l j))

/-- For any dimension $d \ge 1$ and ANY $\ell_1$-projection selector `proj` onto
$\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$, evaluating at the all-$U\mathbf{e}_1$ dataset gives
the lower bound $\frac{1}{\sum_{\ell'} m_{\ell'}} \sum_{\ell, j} (U - b_j^{(\ell)}) \le
\beta^{(d)}(\overline{f}_{\mathrm{proj}})$. -/
theorem biasError_clippedMeanEstimatorWith_ge_sum_sub_b {L d : ℕ} [NeZero d] {m : Fin L → ℕ}
    {U : ℝ} (hU : 0 < U) (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x)) :
    (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ) ≤
      biasError U (clippedMeanEstimatorWith proj) := by
  have hBdd :
      BddAbove ((fun D ↦ l1Norm (sampleMean m D - clippedMeanEstimatorWith proj D)) ''
        ValidDataset L d m U) := by
    refine ⟨(∑ l : Fin L, ∑ j : Fin (m l), max (P.a l j) (U - P.b l j)) / (totalSamples m : ℝ),
      ?_⟩
    rintro _ ⟨D, hD, rfl⟩
    exact l1Norm_sampleMean_sub_clippedMeanEstimatorWith_le P hproj hD
  let DU : Dataset L d m := fun _ _ ↦ singleVec 0 U
  have hDU : DU ∈ ValidDataset L d m U :=
    mem_validDataset_iff.mpr fun _ _ ↦ singleVec_mem_simplex 0 hU.le le_rfl
  have hyU : ∀ l j, proj l j (DU l j) = singleVec 0 (P.b l j) := fun l j ↦
    isL1Projection_annulus_singleVec_top (P.a_nonneg l j) (P.a_le_b l j) (P.b_le_U l j) hU 0
      (hproj l j (singleVec 0 U) (singleVec_mem_simplex 0 hU.le le_rfl))
  have hval :
      l1Norm (sampleMean m DU - clippedMeanEstimatorWith proj DU) =
        (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ) := by
    rw [l1Norm_sampleMean_sub_clippedMeanEstimatorWith, div_eq_inv_mul]
    congr 1
    let S : ℝ := ∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)
    have hS_nonneg : 0 ≤ S :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.b_le_U l j)
    have hvec :
        (∑ l : Fin L, ∑ j : Fin (m l), (DU l j - proj l j (DU l j))) = singleVec (0 : Fin d) S := by
      ext i
      simp only [Finset.sum_apply, Pi.sub_apply, hyU, DU, singleVec_apply, S]
      split_ifs with hi
      · rfl
      · simp
    rw [hvec, l1Norm_singleVec, abs_of_nonneg hS_nonneg]
  rw [← hval, biasError_def]
  exact le_csSup hBdd ⟨DU, hDU, rfl⟩

end Papers.arxiv_2502_04749
