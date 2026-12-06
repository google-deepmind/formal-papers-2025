module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Anna Yesypenko, James
   Levitt, Per-Gunnar Martinsson, "Randomized Block Low-Rank Matrix Compression by Tagging",
   arXiv:2501.05528v2, https://arxiv.org/abs/2501.05528v2, DOI: https://doi.org/10.1137/25m175857x.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05528.Tagging
public import PaperLib.LinearAlgebra.Grassmannian.PluckerEquivariance
public import TauCeti.Topology.Grassmannian.Plucker
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tagging Matrix Selection, Plücker Geometry, and Aspect-Ratio Optimization

Formalization of Section 5 of `arXiv:2501.05528v2` (*"Randomized Block Low-Rank Matrix
Compression by Tagging"* by Katherine J. Pearce, Anna Yesypenko, James Levitt, and Per-Gunnar
Martinsson):

1. **Projected tags and aspect ratios (`projectedTags`, `maxFarFieldTag`, `minFarFieldTag`,
   `aspectRatio`)**:
   - Projected tag vector `T *ᵥ z` weighting each block `G_j` in the tagged linear combination
     of extended test matrices, vanishing on `closedNeighbors G i`.
   - Far-field extreme magnitudes `maxFarFieldTag` and `minFarFieldTag` via `Finset.sup'` and
     `Finset.inf'` on `(farField G i).Nonempty`, and the block aspect ratio
     `aspectRatio G T z i hF = maxFarFieldTag G T z i hF / minFarFieldTag G T z i hF`.
   - Proofs of `1 ≤ aspectRatio G T z i hF`, the unit-aspect-ratio characterization
     `aspectRatio_eq_one_iff`, and nonzero scalar-multiplication invariance `aspectRatio_smul`.
2. **Alternating-cofactor null-space formula and determinant expansion (`cofactorNullVec`,
   `dotProduct_cofactorNullVec_eq_det`, `mulVec_cofactorNullVec`,
   `det_snoc_eq_neg_one_pow_mul_dotProduct`)**:
   - Repaired alternating-cofactor null-space vector
     `cofactorNullVec M c = (-1) ^ (c : ℕ) * (M.submatrix id (Fin.succAbove c)).det` for
     `M : Matrix (Fin s) (Fin (s + 1)) R`.
   - First-row Laplace expansion `w ⬝ᵥ cofactorNullVec M = (Matrix.of (Fin.cases w M)).det`,
     exact null-space annihilation `M *ᵥ cofactorNullVec M = 0`, and last-row expansion
     `(Matrix.of (Fin.snoc M w)).det = (-1) ^ s * (w ⬝ᵥ cofactorNullVec M)`.
3. **Grassmannian Plücker embedding, Plücker relations, and spread objective
   (`taggingGrassmannian`, `taggingPluckerPoint`, `aeval_tagging_pluckerQuadric`,
   `pluckerSpreadObjective`)**:
   - Identification of projected tags `projectedTags T (cofactorNullVec (T.submatrix ν id)) j`
     with maximal Plücker minors `(Tᵀ).pluckerMinor (Fin.cases j ν)` and (in magnitude) with
     `TauCeti.plucker Tᵀ`.
   - Right `GL_{s+1}` equivariance of cofactor projected tags (`det g` scaling) and invariance of
     `aspectRatio`.
   - Grassmannian subspace `taggingGrassmannian` in `TauCeti.finiteGrassmannian ℝ ℓ b`,
     injective Plücker point `taggingPluckerPoint`, universal quadratic Plücker vanishing
     `aeval_tagging_pluckerQuadric`, and nonnegativity / zero-locus characterization of the
     empirical variance objective `pluckerSpreadObjective`.
4. **Multi-tag unit-hypersphere parameterization (`multiTagVec`, `twoTagCircleVec`)**:
   - Linear combinations `X *ᵥ α` of orthonormal null-space columns `taggingNullMatrix G T i hs`,
     annihilation of `taggingSubmatrix G T i`, Euclidean norm preservation
     `normSq_multiTagVec_eq`, and the two-dimensional trigonometric circle parameterization
     `twoTagCircleVec x₁ x₂ θ = Real.cos θ • x₁ + Real.sin θ • x₂`.

## Main declarations

- `Papers.arxiv_2501_05528.projectedTags`,
  `Papers.arxiv_2501_05528.projectedTags_eq_zero_of_mem_closedNeighbors`,
  `Papers.arxiv_2501_05528.tagging_rowSketch_eq_projectedTags`,
  `Papers.arxiv_2501_05528.maxFarFieldTag`,
  `Papers.arxiv_2501_05528.minFarFieldTag`,
  `Papers.arxiv_2501_05528.aspectRatio`,
  `Papers.arxiv_2501_05528.one_le_aspectRatio`,
  `Papers.arxiv_2501_05528.aspectRatio_eq_one_iff`,
  `Papers.arxiv_2501_05528.aspectRatio_smul`.
- `Papers.arxiv_2501_05528.cofactorNullVec`,
  `Papers.arxiv_2501_05528.cofactorNullVec_fin_three_apply`,
  `Papers.arxiv_2501_05528.cofactorNullVec_ne_zero_of_linearIndependent`,
  `Papers.arxiv_2501_05528.dotProduct_cofactorNullVec_eq_det`,
  `Papers.arxiv_2501_05528.mulVec_cofactorNullVec`,
  `Papers.arxiv_2501_05528.det_snoc_eq_neg_one_pow_mul_dotProduct`,
  `Papers.arxiv_2501_05528.det_snoc_fin_three`.
- `Papers.arxiv_2501_05528.projectedTags_cofactorNullVec_eq_pluckerMinor`,
  `Papers.arxiv_2501_05528.abs_projectedTags_cofactorNullVec_eq_abs_plucker`,
  `Papers.arxiv_2501_05528.projectedTags_cofactorNullVec_mul_generalLinearGroup`,
  `Papers.arxiv_2501_05528.aspectRatio_cofactorNullVec_mul_generalLinearGroup`,
  `Papers.arxiv_2501_05528.taggingGrassmannian`,
  `Papers.arxiv_2501_05528.taggingPluckerPoint`,
  `Papers.arxiv_2501_05528.taggingPluckerPoint_injective`,
  `Papers.arxiv_2501_05528.aeval_tagging_pluckerQuadric`,
  `Papers.arxiv_2501_05528.pluckerBlockMean`,
  `Papers.arxiv_2501_05528.pluckerSpreadObjective`,
  `Papers.arxiv_2501_05528.pluckerSpreadObjective_nonneg`,
  `Papers.arxiv_2501_05528.pluckerSpreadObjective_eq_zero_iff`,
  `Papers.arxiv_2501_05528.aspectRatio_eq_one_of_pluckerSpreadObjective_eq_zero`.
- `Papers.arxiv_2501_05528.multiTagVec`,
  `Papers.arxiv_2501_05528.taggingSubmatrix_mulVec_multiTagVec_eq_zero`,
  `Papers.arxiv_2501_05528.normSq_multiTagVec_eq`,
  `Papers.arxiv_2501_05528.twoTagCircleVec`,
  `Papers.arxiv_2501_05528.taggingSubmatrix_mulVec_twoTagCircleVec_eq_zero`,
  `Papers.arxiv_2501_05528.normSq_twoTagCircleVec_eq_one`.

## Source correspondence

- `sec_tagmat_selection.tex`, Section 5:
  - Subsection 5.1, Eq. (5.1): `projectedTags`,
    `projectedTags_eq_zero_of_mem_closedNeighbors`, `tagging_rowSketch_eq_projectedTags`,
    `maxFarFieldTag`, `minFarFieldTag`, `aspectRatio`, `one_le_aspectRatio`,
    `aspectRatio_eq_one_iff`, `aspectRatio_smul`.
  - Subsection 5.2, Eq. (5.12):
    `cofactorNullVec`, `cofactorNullVec_fin_three_apply`,
    `cofactorNullVec_ne_zero_of_linearIndependent`, `dotProduct_cofactorNullVec_eq_det`,
    `mulVec_cofactorNullVec`, `det_snoc_eq_neg_one_pow_mul_dotProduct`,
    `det_snoc_fin_three`.
  - Subsection 5.2 and Subsubsection 5.2.2, Definitions 5.1–5.2, Eq. (5.26):
    `projectedTags_cofactorNullVec_eq_pluckerMinor`,
    `abs_projectedTags_cofactorNullVec_eq_abs_plucker`,
    `projectedTags_cofactorNullVec_mul_generalLinearGroup`,
    `aspectRatio_cofactorNullVec_mul_generalLinearGroup`, `taggingGrassmannian`,
    `taggingPluckerPoint`, `taggingPluckerPoint_injective`, `aeval_tagging_pluckerQuadric`,
    `pluckerBlockMean`, `pluckerSpreadObjective`, `pluckerSpreadObjective_nonneg`,
    `pluckerSpreadObjective_eq_zero_iff`,
    `aspectRatio_eq_one_of_pluckerSpreadObjective_eq_zero`.
  - Subsection 5.3: `multiTagVec`,
    `taggingSubmatrix_mulVec_multiTagVec_eq_zero`, `normSq_multiTagVec_eq`, `twoTagCircleVec`,
    `taggingSubmatrix_mulVec_twoTagCircleVec_eq_zero`, `normSq_twoTagCircleVec_eq_one`.

## Formalization Notes

- In `sec_tagmat_selection.tex` (Eq. (5.2) and Eq. (5.12)), the
  Cramer-rule null-space vector `z^{(3)} = [z_1^{(3)}, z_2^{(3)}, z_3^{(3)}, z_4^{(3)}]^*` is
  written with `+1` in front of all four `3 × 3` subdeterminants, omitting the alternating
  cofactor signs `(-1)^{c - 1}` needed for `T^{(3)} z^{(3)} = 0`
  (`exists_cofactorNullVec_ne_zero_and_unsigned_not_null`). In addition, placing `t_j^*` as
  the last row in Eq. (5.12) rather than the first row multiplies the expansion by
  `(-1)^s` (`= -1` for `s = 3`, `det_snoc_eq_neg_one_pow_mul_dotProduct`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2501_05528

/-! ### 1. Projected Tags and Aspect Ratios -/

section ProjectedTagsAndAspectRatio

private lemma finset_sup'_mul_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ℝ} (ha : 0 ≤ a) (f : ι → ℝ) :
    s.sup' hs (fun x ↦ a * f x) = a * s.sup' hs f := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · refine le_antisymm ?_ ?_
    · exact Finset.sup'_le hs _ fun x hx ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) ha
    · rw [← le_div_iff₀' ha_pos]
      exact Finset.sup'_le hs _ fun x hx ↦
        (le_div_iff₀' ha_pos).mpr (Finset.le_sup' (fun y ↦ a * f y) hx)

private lemma finset_inf'_mul_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ℝ} (ha : 0 ≤ a) (f : ι → ℝ) :
    s.inf' hs (fun x ↦ a * f x) = a * s.inf' hs f := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' ha_pos]
      exact Finset.le_inf' hs _ fun x hx ↦
        (div_le_iff₀' ha_pos).mpr (Finset.inf'_le (fun y ↦ a * f y) hx)
    · exact Finset.le_inf' hs _ fun x hx ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le f hx) ha

/-- Projected tag vector `T *ᵥ z` whose `j`-th entry `∑ c, T j c * z c` weights block `G_j` in
the `z`-linear combination of the extended test matrices. -/
@[nolint defsWithUnderscore]
def projectedTags {b ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (z : Fin ℓ → 𝕜) : Fin b → 𝕜 :=
  T *ᵥ z

/-- Definitional formula for `projectedTags`. -/
theorem projectedTags_def {b ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (z : Fin ℓ → 𝕜) :
    projectedTags T z = T *ᵥ z := by rfl

/-- Entrywise evaluation of `projectedTags`. -/
@[simp, grind =]
theorem projectedTags_apply {b ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (z : Fin ℓ → 𝕜) (j : Fin b) :
    projectedTags T z j = ∑ c : Fin ℓ, T j c * z c := by rfl

/-- Scaling compatibility for `projectedTags`. -/
@[simp, grind =]
theorem projectedTags_smul {b ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (α : 𝕜) (z : Fin ℓ → 𝕜) :
    projectedTags T (α • z) = α • projectedTags T z := by
  ext j
  simp only [projectedTags_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Additivity of `projectedTags`. -/
@[simp, grind =]
theorem projectedTags_add {b ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (z₁ z₂ : Fin ℓ → 𝕜) :
    projectedTags T (z₁ + z₂) = projectedTags T z₁ + projectedTags T z₂ := by
  ext j
  simp only [projectedTags_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Negation compatibility of `projectedTags`. -/
@[simp, grind =]
theorem projectedTags_neg {b ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (z : Fin ℓ → 𝕜) :
    projectedTags T (-z) = -projectedTags T z := by
  ext j
  simp only [projectedTags_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Near-field vanishing of `projectedTags`: if `z` annihilates `taggingSubmatrix G T i`, then
`projectedTags T z j = 0` for every near-field block `j ∈ closedNeighbors G i`. -/
theorem projectedTags_eq_zero_of_mem_closedNeighbors {b ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) {i j : Fin b} {z : Fin ℓ → 𝕜}
    (hz : taggingSubmatrix G T i *ᵥ z = 0) (hj : j ∈ closedNeighbors G i) :
    projectedTags T z j = 0 := by
  rw [projectedTags_apply]
  exact sum_tag_mul_eq_zero_of_mem_closedNeighbors G T hz hj

/-- Projected-tag row-sketch identity written directly in terms of `projectedTags`. -/
theorem tagging_rowSketch_eq_projectedTags {b m n r ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (gen : Fin b → Matrix (Fin n) (Fin r) 𝕜)
    {i : Fin b} {z : Fin ℓ → 𝕜}
    (hz : taggingSubmatrix G T i *ᵥ z = 0) :
    (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i) =
      ∑ q ∈ farField G i, projectedTags T z q • (blockSubmatrix A i q * gen q) :=
  tagging_rowSketch_eq G T A gen hz

/-- Maximum magnitude `max_{j ∈ ℱ_i} |projectedTags T z j|` over the nonempty far-field
`farField G i` of block `i`. -/
@[nolint defsWithUnderscore]
noncomputable def maxFarFieldTag {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) : ℝ :=
  (farField G i).sup' hF fun j ↦ |projectedTags T z j|

/-- Minimum magnitude `min_{j ∈ ℱ_i} |projectedTags T z j|` over the nonempty far-field
`farField G i` of block `i`. -/
@[nolint defsWithUnderscore]
noncomputable def minFarFieldTag {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) : ℝ :=
  (farField G i).inf' hF fun j ↦ |projectedTags T z j|

/-- Far-field projected-tag aspect ratio `ρ^{(i)} = maxFarFieldTag / minFarFieldTag` of block
`i`. -/
@[nolint defsWithUnderscore]
noncomputable def aspectRatio {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) : ℝ :=
  maxFarFieldTag G T z i hF / minFarFieldTag G T z i hF

/-- Definitional formula for `maxFarFieldTag`. -/
theorem maxFarFieldTag_def {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) :
    maxFarFieldTag G T z i hF = (farField G i).sup' hF fun j ↦ |projectedTags T z j| := by rfl

/-- Definitional formula for `minFarFieldTag`. -/
theorem minFarFieldTag_def {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) :
    minFarFieldTag G T z i hF = (farField G i).inf' hF fun j ↦ |projectedTags T z j| := by rfl

/-- Definitional formula for `aspectRatio`. -/
theorem aspectRatio_def {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) :
    aspectRatio G T z i hF = maxFarFieldTag G T z i hF / minFarFieldTag G T z i hF := by rfl

/-- Every far-field projected tag magnitude is bounded above by `maxFarFieldTag`. -/
theorem le_maxFarFieldTag_of_mem {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) {j : Fin b} (hj : j ∈ farField G i) :
    |projectedTags T z j| ≤ maxFarFieldTag G T z i hF :=
  Finset.le_sup' (fun q ↦ |projectedTags T z q|) hj

/-- `minFarFieldTag` is bounded above by every far-field projected tag magnitude. -/
theorem minFarFieldTag_le_of_mem {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) {j : Fin b} (hj : j ∈ farField G i) :
    minFarFieldTag G T z i hF ≤ |projectedTags T z j| :=
  Finset.inf'_le (fun q ↦ |projectedTags T z q|) hj

/-- `minFarFieldTag` is nonnegative. -/
theorem nonneg_minFarFieldTag {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) :
    0 ≤ minFarFieldTag G T z i hF :=
  Finset.le_inf' hF _ fun _ _ ↦ abs_nonneg _

/-- `minFarFieldTag` is at most `maxFarFieldTag`. -/
theorem minFarFieldTag_le_maxFarFieldTag {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) :
    minFarFieldTag G T z i hF ≤ maxFarFieldTag G T z i hF := by
  obtain ⟨j₀, hj₀⟩ := id hF
  exact (minFarFieldTag_le_of_mem G T z i hF hj₀).trans
    (le_maxFarFieldTag_of_mem G T z i hF hj₀)

/-- `minFarFieldTag` is strictly positive if and only if all far-field projected tags are
nonzero. -/
theorem minFarFieldTag_pos_iff {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) :
    0 < minFarFieldTag G T z i hF ↔ ∀ j ∈ farField G i, projectedTags T z j ≠ 0 := by
  rw [minFarFieldTag_def, Finset.lt_inf'_iff]
  simp only [abs_pos]

/-- Whenever `0 < minFarFieldTag G T z i hF`, the aspect ratio satisfies `1 ≤ aspectRatio`. -/
theorem one_le_aspectRatio_of_pos {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) (hmin : 0 < minFarFieldTag G T z i hF) :
    1 ≤ aspectRatio G T z i hF := by
  rw [aspectRatio_def, one_le_div hmin]
  exact minFarFieldTag_le_maxFarFieldTag G T z i hF

/-- Whenever every far-field projected tag is nonzero, `1 ≤ aspectRatio G T z i hF`. -/
theorem one_le_aspectRatio {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty)
    (hz : ∀ j ∈ farField G i, projectedTags T z j ≠ 0) :
    1 ≤ aspectRatio G T z i hF :=
  one_le_aspectRatio_of_pos G T z i hF ((minFarFieldTag_pos_iff G T z i hF).mpr hz)

/-- Unit aspect ratio characterization: when every far-field projected tag is nonzero,
`aspectRatio G T z i hF = 1` if and only if all far-field projected tags have equal positive
magnitude `c`. -/
theorem aspectRatio_eq_one_iff {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty)
    (hz : ∀ j ∈ farField G i, projectedTags T z j ≠ 0) :
    aspectRatio G T z i hF = 1 ↔
      ∃ c > 0, ∀ j ∈ farField G i, |projectedTags T z j| = c := by
  have hmin : 0 < minFarFieldTag G T z i hF := (minFarFieldTag_pos_iff G T z i hF).mpr hz
  rw [aspectRatio_def, div_eq_one_iff_eq hmin.ne']
  constructor
  · intro hmax
    refine ⟨minFarFieldTag G T z i hF, hmin, fun j hj ↦ ?_⟩
    refine le_antisymm ?_ (minFarFieldTag_le_of_mem G T z i hF hj)
    rw [← hmax]
    exact le_maxFarFieldTag_of_mem G T z i hF hj
  · rintro ⟨c, _, hc⟩
    have hsup : maxFarFieldTag G T z i hF = c := by
      rw [maxFarFieldTag_def, Finset.sup'_congr hF rfl fun j hj ↦ hc j hj, Finset.sup'_const]
    have hinf : minFarFieldTag G T z i hF = c := by
      rw [minFarFieldTag_def, Finset.inf'_congr hF rfl fun j hj ↦ hc j hj, Finset.inf'_const]
    rw [hsup, hinf]

/-- Scaling `z` by `α : ℝ` scales `maxFarFieldTag` by `|α|`. -/
theorem maxFarFieldTag_smul {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) (α : ℝ) :
    maxFarFieldTag G T (α • z) i hF = |α| * maxFarFieldTag G T z i hF := by
  simp only [maxFarFieldTag_def, projectedTags_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact finset_sup'_mul_nonneg (farField G i) hF (abs_nonneg α) fun j ↦ |projectedTags T z j|

/-- Scaling `z` by `α : ℝ` scales `minFarFieldTag` by `|α|`. -/
theorem minFarFieldTag_smul {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) (α : ℝ) :
    minFarFieldTag G T (α • z) i hF = |α| * minFarFieldTag G T z i hF := by
  simp only [minFarFieldTag_def, projectedTags_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact finset_inf'_mul_nonneg (farField G i) hF (abs_nonneg α) fun j ↦ |projectedTags T z j|

/-- Scale invariance of `aspectRatio` under nonzero scalar multiples `α • z`. -/
theorem aspectRatio_smul {b ℓ : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) (i : Fin b)
    (hF : (farField G i).Nonempty) {α : ℝ} (hα : α ≠ 0) :
    aspectRatio G T (α • z) i hF = aspectRatio G T z i hF := by
  rw [aspectRatio_def, maxFarFieldTag_smul, minFarFieldTag_smul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hα), aspectRatio_def]

end ProjectedTagsAndAspectRatio

/-! ### 2. Alternating-Cofactor Null-Space Formula and Determinant Expansion -/

section CofactorNullSpace

/-- Alternating-cofactor null-space vector of an `s × (s + 1)` matrix `M` over a commutative
ring `R`, whose `c`-th entry is `(-1) ^ (c : ℕ) * (M.submatrix id (Fin.succAbove c)).det`. -/
@[nolint defsWithUnderscore]
def cofactorNullVec {s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin s) (Fin (s + 1)) R) : Fin (s + 1) → R :=
  fun c : Fin (s + 1) ↦ (-1) ^ (c : ℕ) * (M.submatrix id (Fin.succAbove c)).det

/-- Definitional formula for `cofactorNullVec`. -/
theorem cofactorNullVec_def {s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin s) (Fin (s + 1)) R) :
    cofactorNullVec M =
      fun c : Fin (s + 1) ↦ (-1) ^ (c : ℕ) * (M.submatrix id (Fin.succAbove c)).det := by rfl

/-- Entrywise evaluation of `cofactorNullVec`. -/
@[simp, grind =]
theorem cofactorNullVec_apply {s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin s) (Fin (s + 1)) R) (c : Fin (s + 1)) :
    cofactorNullVec M c = (-1) ^ (c : ℕ) * (M.submatrix id (Fin.succAbove c)).det := by rfl

/-- First-row Laplace expansion identity: pairing any row vector `w : Fin (s + 1) → R` with
`cofactorNullVec M` equals the `(s + 1) × (s + 1)` determinant `(Matrix.of (Fin.cases w M)).det`
obtained by prepending `w` as row `0` above `M`. -/
theorem dotProduct_cofactorNullVec_eq_det {s : ℕ} {R : Type*} [CommRing R]
    (w : Fin (s + 1) → R) (M : Matrix (Fin s) (Fin (s + 1)) R) :
    w ⬝ᵥ cofactorNullVec M = (Matrix.of (Fin.cases w M)).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [dotProduct, cofactorNullVec_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrow0 : Fin.cases (motive := fun _ ↦ Fin (s + 1) → R) w M 0 c = w c := by rfl
  have hsub : (Matrix.of (Fin.cases w M)).submatrix Fin.succ (Fin.succAbove c) =
      M.submatrix id (Fin.succAbove c) := by
    ext r k
    rfl
  rw [hrow0, hsub]
  ring

/-- Null-space annihilation by `cofactorNullVec`: for every `s × (s + 1)` matrix `M` over a
commutative ring `R`, `M *ᵥ cofactorNullVec M = 0`. -/
theorem mulVec_cofactorNullVec {s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin s) (Fin (s + 1)) R) :
    M *ᵥ cofactorNullVec M = 0 := by
  ext i
  change M i ⬝ᵥ cofactorNullVec M = 0
  rw [dotProduct_cofactorNullVec_eq_det]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (funext fun _ ↦ rfl)

/-- Last-row determinant expansion: placing `w` as the bottom row (`Fin.snoc M w`) rather than
the top row scales `w ⬝ᵥ cofactorNullVec M` by `(-1) ^ s`. -/
theorem det_snoc_eq_neg_one_pow_mul_dotProduct {s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin s) (Fin (s + 1)) R) (w : Fin (s + 1) → R) :
    (Matrix.of (Fin.snoc M w)).det = (-1) ^ s * (w ⬝ᵥ cofactorNullVec M) := by
  have hmat : Matrix.of (Fin.snoc M w) =
      (Matrix.of (Fin.cases w M)).submatrix (finRotate (s + 1)) id := by
    ext r c
    refine Fin.lastCases ?_ (fun k ↦ ?_) r
    · have hl : Fin.snoc (α := fun _ ↦ Fin (s + 1) → R) M w (Fin.last s) c = w c :=
        congrFun (Fin.snoc_last (α := fun _ ↦ Fin (s + 1) → R) w M) c
      have hc : Fin.cases (motive := fun _ ↦ Fin (s + 1) → R) w M
          (finRotate (s + 1) (Fin.last s)) c = w c := by
        rw [finRotate_last]
        rfl
      exact hl.trans hc.symm
    · have hs : Fin.snoc (α := fun _ ↦ Fin (s + 1) → R) M w k.castSucc c = M k c :=
        congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin (s + 1) → R) w M k) c
      have hcases : ∀ j : Fin (s + 1), j = k.succ →
          Fin.cases (motive := fun _ ↦ Fin (s + 1) → R) w M j c = M k c := by
        rintro _ rfl
        rfl
      exact hs.trans (hcases _ (finRotate_of_lt k.isLt)).symm
  rw [hmat, Matrix.det_permute, sign_finRotate, Nat.add_sub_cancel,
    dotProduct_cofactorNullVec_eq_det]
  simp

/-- In the `s = 3` (`3 × 4` tagging submatrix) case, placing `w` as the last row introduces
the sign `(-1) ^ 3 = -1`. -/
theorem det_snoc_fin_three {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 4) R) (w : Fin 4 → R) :
    (Matrix.of (Fin.snoc M w)).det = -(w ⬝ᵥ cofactorNullVec M) := by
  rw [det_snoc_eq_neg_one_pow_mul_dotProduct]
  norm_num

/-- Annihilation of `taggingSubmatrix G T i` by `cofactorNullVec (T.submatrix ν id)` whenever
the tuple `ν : Fin s → Fin b` covers `closedNeighbors G i`. -/
theorem taggingSubmatrix_mulVec_cofactorNullVec_eq_zero {b s : ℕ} {R : Type*} [CommRing R]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin (s + 1)) R) (i : Fin b) (ν : Fin s → Fin b)
    (hcov : ∀ q ∈ closedNeighbors G i, ∃ r : Fin s, ν r = q) :
    taggingSubmatrix G T i *ᵥ cofactorNullVec (T.submatrix ν id) = 0 := by
  ext ⟨q, hq⟩
  obtain ⟨r, rfl⟩ := hcov q hq
  have hrow : (taggingSubmatrix G T i *ᵥ cofactorNullVec (T.submatrix ν id)) ⟨ν r, hq⟩ =
      ((T.submatrix ν id) *ᵥ cofactorNullVec (T.submatrix ν id)) r := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow, mulVec_cofactorNullVec]
  rfl

/-- Explicit alternating-sign components of `cofactorNullVec M` for a `3 × 4` matrix `M`. -/
theorem cofactorNullVec_fin_three_apply {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 4) R) :
    cofactorNullVec M 0 = (M.submatrix id (Fin.succAbove 0)).det ∧
    cofactorNullVec M 1 = -(M.submatrix id (Fin.succAbove 1)).det ∧
    cofactorNullVec M 2 = (M.submatrix id (Fin.succAbove 2)).det ∧
    cofactorNullVec M 3 = -(M.submatrix id (Fin.succAbove 3)).det := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [cofactorNullVec_apply]
    norm_num

/-- Non-triviality of `cofactorNullVec`: over a field `K`, if the `s` rows of
`M : Matrix (Fin s) (Fin (s + 1)) K` are linearly independent, then `cofactorNullVec M ≠ 0`. -/
theorem cofactorNullVec_ne_zero_of_linearIndependent {s : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin s) (Fin (s + 1)) K) (hM : LinearIndependent K M) :
    cofactorNullVec M ≠ 0 := by
  obtain ⟨I, hI⟩ := Function.ne_iff.1 ((TauCeti.plucker_ne_zero_iff M).2 hM)
  let e : Fin s ↪ Fin (s + 1) := (Set.powersetCard.ofFinEmbEquiv.symm I).toEmbedding
  have he : (M.submatrix id e).det ≠ 0 := by
    change (Matrix.of fun i j ↦ M i ((Set.powersetCard.ofFinEmbEquiv.symm I) j)).det ≠ 0
    rw [← TauCeti.plucker_apply M I]
    exact hI
  have hex : ∃ c : Fin (s + 1), ∀ r : Fin s, e r ≠ c := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin (s + 1))) ⊆ Finset.univ.image e := by
      intro x _
      obtain ⟨r, hr⟩ := hall x
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at hle
    omega
  obtain ⟨c, hce⟩ := hex
  have hex_pre : ∀ x : Fin (s + 1), x ≠ c → ∃ r : Fin s, Fin.succAbove c r = x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · refine ⟨⟨x.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ c.isLt)⟩, ?_⟩
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      rfl
    · have hx0 : x ≠ 0 := Fin.ne_zero_of_lt hgt
      have hle : c ≤ (x.pred hx0).castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
        omega
      refine ⟨x.pred hx0, ?_⟩
      rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_pred]
  choose f hf using fun r ↦ hex_pre (e r) (hce r)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hr
    apply e.injective
    rw [← hf r₁, ← hf r₂, hr]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let σ : Equiv.Perm (Fin s) := Equiv.ofBijective f hf_bij
  have hsub : M.submatrix id e = (M.submatrix id (Fin.succAbove c)).submatrix id σ := by
    ext r k
    exact congrArg (M r) (hf k).symm
  rw [hsub, Matrix.det_permute'] at he
  have hdet_ne : (M.submatrix id (Fin.succAbove c)).det ≠ 0 := right_ne_zero_of_mul he
  have hentry : cofactorNullVec M c ≠ 0 := by
    rw [cofactorNullVec_apply]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet_ne
  intro h0
  exact hentry (by rw [h0, Pi.zero_apply])

end CofactorNullSpace

/-! ### 3. Grassmannian Plücker Embedding, Relations, and Spread Objective -/

section PluckerGeometryAndOptimization

/-- Identification of cofactor projected tags with maximal Plücker minors: for any
`T : Matrix (Fin b) (Fin (s + 1)) R`, `ν : Fin s → Fin b`, and `j : Fin b`, the `j`-th
projected tag of `cofactorNullVec (T.submatrix ν id)` equals `(Tᵀ).pluckerMinor (Fin.cases j ν)`.
-/
theorem projectedTags_cofactorNullVec_eq_pluckerMinor {b s : ℕ} {R : Type*} [CommRing R]
    (T : Matrix (Fin b) (Fin (s + 1)) R) (ν : Fin s → Fin b) (j : Fin b) :
    projectedTags T (cofactorNullVec (T.submatrix ν id)) j =
      (Tᵀ).pluckerMinor (Fin.cases j ν) := by
  rw [projectedTags_def]
  change T j ⬝ᵥ cofactorNullVec (T.submatrix ν id) = _
  rw [dotProduct_cofactorNullVec_eq_det, Matrix.pluckerMinor_def, Matrix.pluckerSubmatrix_def,
    ← Matrix.det_transpose]
  congr 1
  ext r c
  refine Fin.cases ?_ (fun k ↦ ?_) c <;> rfl

/-- Identification of the magnitude of each far-field cofactor projected tag with the magnitude of
the corresponding unsigned `TauCeti.plucker` coordinate of `Tᵀ` when `ν : Fin s ↪o Fin b` and
`j ∉ Set.range ν`. -/
theorem abs_projectedTags_cofactorNullVec_eq_abs_plucker {b s : ℕ}
    (T : Matrix (Fin b) (Fin (s + 1)) ℝ) (ν : Fin s ↪o Fin b) {j : Fin b}
    (hj : j ∉ Set.range ν) :
    |projectedTags T (cofactorNullVec (T.submatrix ν id)) j| =
      |TauCeti.plucker Tᵀ
        (Set.powersetCard.ofFinEmb (s + 1) (Fin b)
          ⟨Fin.cases j ν, Fin.cons_injective_of_injective hj ν.injective⟩)| := by
  let e : Fin (s + 1) ↪ Fin b :=
    ⟨Fin.cases j ν, Fin.cons_injective_of_injective hj ν.injective⟩
  rw [projectedTags_cofactorNullVec_eq_pluckerMinor, Matrix.pluckerMinor_def,
    Matrix.pluckerSubmatrix_def]
  obtain ⟨σ, hσ⟩ := (Tᵀ).exists_det_submatrix_eq_sign_mul_plucker e
  have hrow : (Tᵀ).row = (Tᵀ : Fin (s + 1) → Fin b → ℝ) := by rfl
  change |(Tᵀ.submatrix id e).det| =
    |TauCeti.plucker Tᵀ (Set.powersetCard.ofFinEmb (s + 1) (Fin b) e)|
  rw [hσ, hrow, abs_mul]
  rcases Int.units_eq_one_or σ.sign with h1 | h1 <;> simp [h1]

/-- Right multiplication of `T` by any `(s + 1) × (s + 1)` matrix `B` scales the cofactor
projected tags by `B.det`. -/
theorem projectedTags_cofactorNullVec_mul {b s : ℕ} {R : Type*} [CommRing R]
    (T : Matrix (Fin b) (Fin (s + 1)) R) (B : Matrix (Fin (s + 1)) (Fin (s + 1)) R)
    (ν : Fin s → Fin b) (j : Fin b) :
    projectedTags (T * B) (cofactorNullVec ((T * B).submatrix ν id)) j =
      B.det * projectedTags T (cofactorNullVec (T.submatrix ν id)) j := by
  rw [projectedTags_cofactorNullVec_eq_pluckerMinor,
    projectedTags_cofactorNullVec_eq_pluckerMinor, Matrix.transpose_mul,
    Matrix.pluckerMinor_mul, Matrix.det_transpose]

/-- Right `GL_{s+1}(R)` equivariance of cofactor projected tags: multiplying `T` on the right by
`g : Matrix.GeneralLinearGroup (Fin (s + 1)) R` scales every projected tag by `g.det`. -/
theorem projectedTags_cofactorNullVec_mul_generalLinearGroup {b s : ℕ} {R : Type*}
    [CommRing R] (T : Matrix (Fin b) (Fin (s + 1)) R)
    (g : Matrix.GeneralLinearGroup (Fin (s + 1)) R) (ν : Fin s → Fin b) (j : Fin b) :
    projectedTags (T * (g : Matrix (Fin (s + 1)) (Fin (s + 1)) R))
        (cofactorNullVec
          ((T * (g : Matrix (Fin (s + 1)) (Fin (s + 1)) R)).submatrix ν id)) j =
      (g : Matrix (Fin (s + 1)) (Fin (s + 1)) R).det *
        projectedTags T (cofactorNullVec (T.submatrix ν id)) j :=
  projectedTags_cofactorNullVec_mul T (g : Matrix (Fin (s + 1)) (Fin (s + 1)) R) ν j

/-- Right `GL_{s+1}(ℝ)` invariance of `aspectRatio` on cofactor null-space vectors: changing basis
in the column space `Col(T)` via `T ↦ T * g` preserves `aspectRatio`. -/
theorem aspectRatio_cofactorNullVec_mul_generalLinearGroup {b s : ℕ}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin (s + 1)) ℝ)
    (g : Matrix.GeneralLinearGroup (Fin (s + 1)) ℝ)
    (ν : Fin s → Fin b) (i : Fin b) (hF : (farField G i).Nonempty) :
    aspectRatio G (T * (g : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ))
        (cofactorNullVec
          ((T * (g : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)).submatrix ν id)) i hF =
      aspectRatio G T (cofactorNullVec (T.submatrix ν id)) i hF := by
  have hdet : (g : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ).det ≠ 0 :=
    (Matrix.GeneralLinearGroup.det g).isUnit.ne_zero
  have hmax :
      maxFarFieldTag G (T * (g : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ))
          (cofactorNullVec
            ((T * (g : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)).submatrix ν id)) i hF =
        |(g : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ).det| *
          maxFarFieldTag G T (cofactorNullVec (T.submatrix ν id)) i hF := by
    simp only [maxFarFieldTag_def, projectedTags_cofactorNullVec_mul_generalLinearGroup, abs_mul]
    exact finset_sup'_mul_nonneg (farField G i) hF (abs_nonneg _) fun j ↦
      |projectedTags T (cofactorNullVec (T.submatrix ν id)) j|
  have hmin :
      minFarFieldTag G (T * (g : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ))
          (cofactorNullVec
            ((T * (g : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)).submatrix ν id)) i hF =
        |(g : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ).det| *
          minFarFieldTag G T (cofactorNullVec (T.submatrix ν id)) i hF := by
    simp only [minFarFieldTag_def, projectedTags_cofactorNullVec_mul_generalLinearGroup, abs_mul]
    exact finset_inf'_mul_nonneg (farField G i) hF (abs_nonneg _) fun j ↦
      |projectedTags T (cofactorNullVec (T.submatrix ν id)) j|
  rw [aspectRatio_def, hmax, hmin, mul_div_mul_left _ _ (abs_ne_zero.mpr hdet), aspectRatio_def]

/-- The `ℓ`-dimensional column space `Col(T) ⊆ ℝ^b` as a point in the real Grassmannian
`TauCeti.finiteGrassmannian ℝ ℓ b` for a full-column-rank tagging matrix `T`. -/
@[nolint defsWithUnderscore]
noncomputable def taggingGrassmannian {b ℓ : ℕ} (T : Matrix (Fin b) (Fin ℓ) ℝ)
    (hT : LinearIndependent ℝ T.col) : TauCeti.finiteGrassmannian ℝ ℓ b :=
  TauCeti.finiteGrassmannian.frameSpan ⟨T.col, hT⟩

/-- Definitional formula for `taggingGrassmannian`. -/
theorem taggingGrassmannian_def {b ℓ : ℕ} (T : Matrix (Fin b) (Fin ℓ) ℝ)
    (hT : LinearIndependent ℝ T.col) :
    taggingGrassmannian T hT = TauCeti.finiteGrassmannian.frameSpan ⟨T.col, hT⟩ := by rfl

/-- The underlying subspace of `taggingGrassmannian T hT` is `Submodule.span ℝ (Set.range T.col)`.
-/
@[simp]
theorem coe_taggingGrassmannian {b ℓ : ℕ} (T : Matrix (Fin b) (Fin ℓ) ℝ)
    (hT : LinearIndependent ℝ T.col) :
    (taggingGrassmannian T hT : Submodule ℝ (Fin b → ℝ)) =
      Submodule.span ℝ (Set.range T.col) :=
  TauCeti.finiteGrassmannian.coe_frameSpan ⟨T.col, hT⟩

/-- The projective Plücker point of `taggingGrassmannian T hT` in
`Projectivization ℝ (Set.powersetCard (Fin b) ℓ → ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def taggingPluckerPoint {b ℓ : ℕ} (T : Matrix (Fin b) (Fin ℓ) ℝ)
    (hT : LinearIndependent ℝ T.col) :
    Projectivization ℝ (Set.powersetCard (Fin b) ℓ → ℝ) :=
  TauCeti.finiteGrassmannian.pluckerMap (taggingGrassmannian T hT)

/-- Definitional formula for `taggingPluckerPoint`. -/
theorem taggingPluckerPoint_def {b ℓ : ℕ} (T : Matrix (Fin b) (Fin ℓ) ℝ)
    (hT : LinearIndependent ℝ T.col) :
    taggingPluckerPoint T hT =
      TauCeti.finiteGrassmannian.pluckerMap (taggingGrassmannian T hT) := by rfl

/-- Explicit representative of `taggingPluckerPoint T hT` via the maximal minors
`TauCeti.plucker Tᵀ`. -/
theorem taggingPluckerPoint_eq_mk {b ℓ : ℕ} (T : Matrix (Fin b) (Fin ℓ) ℝ)
    (hT : LinearIndependent ℝ T.col) :
    taggingPluckerPoint T hT =
      Projectivization.mk ℝ (TauCeti.plucker Tᵀ)
        ((TauCeti.plucker_ne_zero_iff Tᵀ).2 hT) :=
  TauCeti.finiteGrassmannian.pluckerMap_frameSpan ⟨T.col, hT⟩

/-- Injectivity of the Plücker embedding: equal `taggingPluckerPoint`s determine the same
column subspace in `TauCeti.finiteGrassmannian ℝ ℓ b`. -/
theorem taggingPluckerPoint_injective {b ℓ : ℕ}
    {T₁ T₂ : Matrix (Fin b) (Fin ℓ) ℝ}
    (hT₁ : LinearIndependent ℝ T₁.col) (hT₂ : LinearIndependent ℝ T₂.col)
    (h : taggingPluckerPoint T₁ hT₁ = taggingPluckerPoint T₂ hT₂) :
    taggingGrassmannian T₁ hT₁ = taggingGrassmannian T₂ hT₂ :=
  TauCeti.finiteGrassmannian.pluckerMap_injective h

/-- Equivalence characterization for equality of `taggingPluckerPoint`s. -/
theorem taggingPluckerPoint_eq_iff {b ℓ : ℕ}
    {T₁ T₂ : Matrix (Fin b) (Fin ℓ) ℝ}
    (hT₁ : LinearIndependent ℝ T₁.col) (hT₂ : LinearIndependent ℝ T₂.col) :
    taggingPluckerPoint T₁ hT₁ = taggingPluckerPoint T₂ hT₂ ↔
      taggingGrassmannian T₁ hT₁ = taggingGrassmannian T₂ hT₂ :=
  TauCeti.finiteGrassmannian.pluckerMap_injective.eq_iff

/-- Right `GL_ℓ(ℝ)` invariance of `taggingGrassmannian` and `taggingPluckerPoint`. -/
theorem taggingGrassmannian_mul_generalLinearGroup {b ℓ : ℕ}
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (hT : LinearIndependent ℝ T.col)
    (g : Matrix.GeneralLinearGroup (Fin ℓ) ℝ) :
    ∃ hTg : LinearIndependent ℝ (T * (g : Matrix (Fin ℓ) (Fin ℓ) ℝ)).col,
      taggingGrassmannian (T * (g : Matrix (Fin ℓ) (Fin ℓ) ℝ)) hTg =
        taggingGrassmannian T hT ∧
      taggingPluckerPoint (T * (g : Matrix (Fin ℓ) (Fin ℓ) ℝ)) hTg =
        taggingPluckerPoint T hT := by
  let gT : Matrix.GeneralLinearGroup (Fin ℓ) ℝ :=
    ⟨(g : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ,
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin ℓ) ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  have hcol : (T * (g : Matrix (Fin ℓ) (Fin ℓ) ℝ)).col =
      (gT • (⟨T.col, hT⟩ : TauCeti.finiteFullRankFrame ℝ ℓ b)).1 := by
    ext j i
    simp [gT, TauCeti.finiteFullRankFrame.coe_smul, Matrix.mul_apply, mul_comm]
  have hTg : LinearIndependent ℝ (T * (g : Matrix (Fin ℓ) (Fin ℓ) ℝ)).col := by
    rw [hcol]
    exact (gT • (⟨T.col, hT⟩ : TauCeti.finiteFullRankFrame ℝ ℓ b)).2
  have hframe : (⟨(T * (g : Matrix (Fin ℓ) (Fin ℓ) ℝ)).col, hTg⟩ :
      TauCeti.finiteFullRankFrame ℝ ℓ b) =
      gT • (⟨T.col, hT⟩ : TauCeti.finiteFullRankFrame ℝ ℓ b) :=
    Subtype.ext hcol
  have hGr : taggingGrassmannian (T * (g : Matrix (Fin ℓ) (Fin ℓ) ℝ)) hTg =
      taggingGrassmannian T hT := by
    rw [taggingGrassmannian_def, hframe, TauCeti.finiteGrassmannian.frameSpan_smul,
      ← taggingGrassmannian_def]
  exact ⟨hTg, hGr, congrArg TauCeti.finiteGrassmannian.pluckerMap hGr⟩

/-- Universal quadratic Plücker relations for the tagging matrix `T`: evaluating any
`Module.Grassmannian.pluckerQuadric ℝ A B` at `TauCeti.plucker Tᵀ` vanishes identically. -/
theorem aeval_tagging_pluckerQuadric {b s : ℕ} (T : Matrix (Fin b) (Fin (s + 1)) ℝ)
    (A : Fin s → Fin b) (B : Fin (s + 2) → Fin b) :
    MvPolynomial.aeval (TauCeti.plucker Tᵀ)
      (Module.Grassmannian.pluckerQuadric ℝ A B) = 0 :=
  Module.Grassmannian.aeval_plucker_pluckerQuadric Tᵀ A B

/-- Explicit quadratic Plücker relation in `Matrix.pluckerMinor` coordinates of `Tᵀ`. -/
theorem sum_pluckerMinor_pluckerQuadric {b s : ℕ} {R : Type*} [CommRing R]
    (T : Matrix (Fin b) (Fin (s + 1)) R) (A : Fin s → Fin b) (B : Fin (s + 2) → Fin b) :
    ∑ r : Fin (s + 2), (-1) ^ (r : ℕ) *
        (Tᵀ).pluckerMinor (Fin.snoc A (B r)) * (Tᵀ).pluckerMinor (B ∘ r.succAbove) = 0 := by
  have heval := (Tᵀ).pluckerEval_pluckerQuadric A B
  rw [Module.Grassmannian.pluckerQuadric_def, map_sum] at heval
  simpa only [map_mul, map_pow, map_neg, map_one, Matrix.pluckerEval_signedPluckerVar] using heval

/-- Empirical mean of the Plücker coordinates `TauCeti.plucker Tᵀ I` over a subset `S` of
`(Fin b)`-subsets of cardinality `k`, guarded against empty `S`. -/
@[nolint defsWithUnderscore]
noncomputable def pluckerBlockMean {b k : ℕ} (T : Matrix (Fin b) (Fin k) ℝ)
    (S : Finset (Set.powersetCard (Fin b) k)) : ℝ :=
  if S.Nonempty then (∑ I ∈ S, TauCeti.plucker Tᵀ I) / (S.card : ℝ) else 0

/-- Definitional formula for `pluckerBlockMean`. -/
theorem pluckerBlockMean_def {b k : ℕ} (T : Matrix (Fin b) (Fin k) ℝ)
    (S : Finset (Set.powersetCard (Fin b) k)) :
    pluckerBlockMean T S =
      if S.Nonempty then (∑ I ∈ S, TauCeti.plucker Tᵀ I) / (S.card : ℝ) else 0 := by rfl

/-- Plücker spread objective: sum over all blocks `i : Fin b` of the empirical squared
deviations `∑ I ∈ sel i, (TauCeti.plucker Tᵀ I - pluckerBlockMean T (sel i)) ^ 2`, guarded when
`(sel i).Nonempty`. -/
@[nolint defsWithUnderscore]
noncomputable def pluckerSpreadObjective {b k : ℕ} (T : Matrix (Fin b) (Fin k) ℝ)
    (sel : Fin b → Finset (Set.powersetCard (Fin b) k)) : ℝ :=
  ∑ i : Fin b, if (sel i).Nonempty then
    ∑ I ∈ sel i, (TauCeti.plucker Tᵀ I - pluckerBlockMean T (sel i)) ^ 2
  else 0

/-- Definitional formula for `pluckerSpreadObjective`. -/
theorem pluckerSpreadObjective_def {b k : ℕ} (T : Matrix (Fin b) (Fin k) ℝ)
    (sel : Fin b → Finset (Set.powersetCard (Fin b) k)) :
    pluckerSpreadObjective T sel =
      ∑ i : Fin b, if (sel i).Nonempty then
        ∑ I ∈ sel i, (TauCeti.plucker Tᵀ I - pluckerBlockMean T (sel i)) ^ 2
      else 0 := by rfl

/-- Nonnegativity of `pluckerSpreadObjective`. -/
theorem pluckerSpreadObjective_nonneg {b k : ℕ} (T : Matrix (Fin b) (Fin k) ℝ)
    (sel : Fin b → Finset (Set.powersetCard (Fin b) k)) :
    0 ≤ pluckerSpreadObjective T sel := by
  rw [pluckerSpreadObjective_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact le_rfl

/-- Zero-locus characterization of `pluckerSpreadObjective`: `pluckerSpreadObjective T sel = 0`
if and only if `TauCeti.plucker Tᵀ` is constant on each selected block subset `sel i`. -/
theorem pluckerSpreadObjective_eq_zero_iff {b k : ℕ} (T : Matrix (Fin b) (Fin k) ℝ)
    (sel : Fin b → Finset (Set.powersetCard (Fin b) k)) :
    pluckerSpreadObjective T sel = 0 ↔
      ∀ i : Fin b, ∀ I ∈ sel i, ∀ J ∈ sel i, TauCeti.plucker Tᵀ I = TauCeti.plucker Tᵀ J := by
  rw [pluckerSpreadObjective_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact le_rfl)]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : (sel i).Nonempty
  · simp only [Finset.mem_univ, hi, ↓reduceIte, true_implies]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp only [sq_eq_zero_iff, sub_eq_zero]
    constructor
    · intro h I hI J hJ
      rw [h I hI, h J hJ]
    · intro h I hI
      have hcard : (sel i).card ≠ 0 := hi.card_ne_zero
      have hsum : ∑ J ∈ sel i, TauCeti.plucker Tᵀ J =
          (sel i).card • TauCeti.plucker Tᵀ I := by
        rw [Finset.sum_congr rfl fun J hJ ↦ h J hJ I hI, Finset.sum_const]
      simp only [pluckerBlockMean_def, hi, ↓reduceIte]
      rw [hsum, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hcard)]
  · simp only [Finset.mem_univ, hi, ↓reduceIte, true_implies]
    rw [Finset.not_nonempty_iff_eq_empty] at hi
    simp [hi]

/-- Existential constant-value form of `pluckerSpreadObjective_eq_zero_iff`. -/
theorem pluckerSpreadObjective_eq_zero_iff_exists {b k : ℕ} (T : Matrix (Fin b) (Fin k) ℝ)
    (sel : Fin b → Finset (Set.powersetCard (Fin b) k)) :
    pluckerSpreadObjective T sel = 0 ↔
      ∀ i : Fin b, ∃ c : ℝ, ∀ I ∈ sel i, TauCeti.plucker Tᵀ I = c := by
  rw [pluckerSpreadObjective_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : (sel i).Nonempty
  · constructor
    · intro h
      obtain ⟨I₀, hI₀⟩ := hi
      exact ⟨TauCeti.plucker Tᵀ I₀, fun I hI ↦ h I hI I₀ hI₀⟩
    · rintro ⟨c, hc⟩ I hI J hJ
      rw [hc I hI, hc J hJ]
  · rw [Finset.not_nonempty_iff_eq_empty] at hi
    simp [hi]

/-- Minimizing `pluckerSpreadObjective` to `0` forces unit far-field aspect ratio
`aspectRatio G T (cofactorNullVec (T.submatrix ν id)) i hF = 1` whenever the selected Plücker
coordinates for block `i` cover all far-field cofactor indices and are nonzero. -/
theorem aspectRatio_eq_one_of_pluckerSpreadObjective_eq_zero {b s : ℕ}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin (s + 1)) ℝ)
    (ν : Fin s ↪o Fin b) (i : Fin b) (hF : (farField G i).Nonempty)
    (hν : ∀ j ∈ farField G i, j ∉ Set.range ν)
    (sel : Fin b → Finset (Set.powersetCard (Fin b) (s + 1)))
    (hsel : ∀ (j : Fin b) (hj : j ∈ farField G i),
      Set.powersetCard.ofFinEmb (s + 1) (Fin b)
        ⟨Fin.cases j ν, Fin.cons_injective_of_injective (hν j hj) ν.injective⟩ ∈ sel i)
    (hobj : pluckerSpreadObjective T sel = 0)
    (hne : ∀ j ∈ farField G i,
      projectedTags T (cofactorNullVec (T.submatrix ν id)) j ≠ 0) :
    aspectRatio G T (cofactorNullVec (T.submatrix ν id)) i hF = 1 := by
  obtain ⟨c, hc⟩ := (pluckerSpreadObjective_eq_zero_iff_exists T sel).1 hobj i
  obtain ⟨j₀, hj₀⟩ := id hF
  have habs : ∀ j ∈ farField G i,
      |projectedTags T (cofactorNullVec (T.submatrix ν id)) j| = |c| := by
    intro j hj
    rw [abs_projectedTags_cofactorNullVec_eq_abs_plucker T ν (hν j hj), hc _ (hsel j hj)]
  have hc_pos : 0 < |c| := by
    rw [← habs j₀ hj₀]
    exact abs_pos.mpr (hne j₀ hj₀)
  exact (aspectRatio_eq_one_iff G T _ i hF hne).2 ⟨|c|, hc_pos, habs⟩

end PluckerGeometryAndOptimization

/-! ### 4. Multi-Tag Unit-Hypersphere Parameterization -/

section MultiTagParameterization

/-- Linear combination `X *ᵥ α` of `s` orthonormal null-space columns `X : Matrix (Fin ℓ) (Fin s) ℝ`
parameterized by `α : Fin s → ℝ`. -/
@[nolint defsWithUnderscore]
def multiTagVec {ℓ s : ℕ} (X : Matrix (Fin ℓ) (Fin s) ℝ) (α : Fin s → ℝ) : Fin ℓ → ℝ :=
  X *ᵥ α

/-- Definitional formula for `multiTagVec`. -/
theorem multiTagVec_def {ℓ s : ℕ} (X : Matrix (Fin ℓ) (Fin s) ℝ) (α : Fin s → ℝ) :
    multiTagVec X α = X *ᵥ α := by rfl

/-- Entrywise evaluation of `multiTagVec`. -/
@[simp, grind =]
theorem multiTagVec_apply {ℓ s : ℕ} (X : Matrix (Fin ℓ) (Fin s) ℝ) (α : Fin s → ℝ) (c : Fin ℓ) :
    multiTagVec X α c = ∑ r : Fin s, X c r * α r := by rfl

/-- Every `multiTagVec` formed from `taggingNullMatrix G T i hs` annihilates the near-field
submatrix `taggingSubmatrix G T i`. -/
theorem taggingSubmatrix_mulVec_multiTagVec_eq_zero {b ℓ s : ℕ}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (i : Fin b)
    {hs : s ≤ ℓ} (hrank : (taggingSubmatrix G T i).rank + s ≤ ℓ) (α : Fin s → ℝ) :
    taggingSubmatrix G T i *ᵥ multiTagVec (taggingNullMatrix G T i hs) α = 0 := by
  rw [multiTagVec_def, Matrix.mulVec_mulVec,
    taggingSubmatrix_mul_taggingNullMatrix_eq_zero G T i hrank, Matrix.zero_mulVec]

/-- Euclidean squared norm preservation: when `Xᵀ * X = 1`, `multiTagVec X α` has squared
Euclidean norm equal to `∑ r : Fin s, (α r) ^ 2`. -/
theorem normSq_multiTagVec_eq {ℓ s : ℕ}
    (X : Matrix (Fin ℓ) (Fin s) ℝ) (hX : Xᵀ * X = 1) (α : Fin s → ℝ) :
    ∑ c : Fin ℓ, (multiTagVec X α c) ^ 2 = ∑ r : Fin s, (α r) ^ 2 := by
  have hdot : ∀ v : Fin ℓ → ℝ, ∑ c : Fin ℓ, (v c) ^ 2 = v ⬝ᵥ v := fun v ↦ by
    simp only [dotProduct, sq]
  have hdot' : ∀ u : Fin s → ℝ, ∑ r : Fin s, (u r) ^ 2 = u ⬝ᵥ u := fun u ↦ by
    simp only [dotProduct, sq]
  rw [multiTagVec_def, hdot, hdot', Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, hX, Matrix.vecMul_one]

/-- Unit-hypersphere preservation for `taggingNullMatrix`: when `∑ r : Fin s, (α r) ^ 2 = 1`,
`multiTagVec (taggingNullMatrix G T i hs) α` has unit Euclidean norm. -/
theorem normSq_multiTagVec_taggingNullMatrix_eq_one {b ℓ s : ℕ}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (i : Fin b) (hs : s ≤ ℓ)
    {α : Fin s → ℝ} (hα : ∑ r : Fin s, (α r) ^ 2 = 1) :
    ∑ c : Fin ℓ, (multiTagVec (taggingNullMatrix G T i hs) α c) ^ 2 = 1 := by
  have hX : (taggingNullMatrix G T i hs)ᵀ * taggingNullMatrix G T i hs = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_taggingNullMatrix_mul_self G T i hs
  rw [normSq_multiTagVec_eq _ hX α, hα]

/-- Two-dimensional unit-circle parameterization
`twoTagCircleVec x₁ x₂ θ = Real.cos θ • x₁ + Real.sin θ • x₂` in a two-dimensional null space.
-/
@[nolint defsWithUnderscore]
noncomputable def twoTagCircleVec {ℓ : ℕ} (x₁ x₂ : Fin ℓ → ℝ) (θ : ℝ) : Fin ℓ → ℝ :=
  Real.cos θ • x₁ + Real.sin θ • x₂

/-- Definitional formula for `twoTagCircleVec`. -/
theorem twoTagCircleVec_def {ℓ : ℕ} (x₁ x₂ : Fin ℓ → ℝ) (θ : ℝ) :
    twoTagCircleVec x₁ x₂ θ = Real.cos θ • x₁ + Real.sin θ • x₂ := by rfl

/-- Entrywise evaluation of `twoTagCircleVec`. -/
@[simp, grind =]
theorem twoTagCircleVec_apply {ℓ : ℕ} (x₁ x₂ : Fin ℓ → ℝ) (θ : ℝ) (c : Fin ℓ) :
    twoTagCircleVec x₁ x₂ θ c = Real.cos θ * x₁ c + Real.sin θ * x₂ c := by rfl

/-- Linear expansion of `projectedTags` along `twoTagCircleVec`. -/
theorem projectedTags_twoTagCircleVec {b ℓ : ℕ} (T : Matrix (Fin b) (Fin ℓ) ℝ)
    (x₁ x₂ : Fin ℓ → ℝ) (θ : ℝ) (j : Fin b) :
    projectedTags T (twoTagCircleVec x₁ x₂ θ) j =
      Real.cos θ * projectedTags T x₁ j + Real.sin θ * projectedTags T x₂ j := by
  simp only [projectedTags_apply, twoTagCircleVec_apply, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun c _ ↦ ?_ <;> ring

/-- Near-field annihilation along the unit circle: if `x₁` and `x₂` lie in the null space of
`taggingSubmatrix G T i`, then `twoTagCircleVec x₁ x₂ θ` annihilates `taggingSubmatrix G T i`
for all `θ : ℝ`. -/
theorem taggingSubmatrix_mulVec_twoTagCircleVec_eq_zero {b ℓ : ℕ}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (i : Fin b)
    {x₁ x₂ : Fin ℓ → ℝ}
    (hx₁ : taggingSubmatrix G T i *ᵥ x₁ = 0)
    (hx₂ : taggingSubmatrix G T i *ᵥ x₂ = 0) (θ : ℝ) :
    taggingSubmatrix G T i *ᵥ twoTagCircleVec x₁ x₂ θ = 0 := by
  rw [twoTagCircleVec_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx₁, hx₂,
    smul_zero, smul_zero, add_zero]

/-- Unit-norm identity along the circle: whenever `x₁` and `x₂` are orthonormal in `ℝ^ℓ`,
`twoTagCircleVec x₁ x₂ θ` has unit Euclidean norm for every `θ : ℝ`. -/
theorem normSq_twoTagCircleVec_eq_one {ℓ : ℕ}
    {x₁ x₂ : Fin ℓ → ℝ}
    (hx₁ : (∑ c : Fin ℓ, (x₁ c) ^ 2) = 1)
    (hx₂ : (∑ c : Fin ℓ, (x₂ c) ^ 2) = 1)
    (horth : (∑ c : Fin ℓ, x₁ c * x₂ c) = 0) (θ : ℝ) :
    ∑ c : Fin ℓ, (twoTagCircleVec x₁ x₂ θ c) ^ 2 = 1 := by
  have hexp : ∀ c : Fin ℓ, (twoTagCircleVec x₁ x₂ θ c) ^ 2 =
      Real.cos θ ^ 2 * (x₁ c) ^ 2 +
        (2 * Real.cos θ * Real.sin θ) * (x₁ c * x₂ c) +
        Real.sin θ ^ 2 * (x₂ c) ^ 2 := fun c ↦ by
    rw [twoTagCircleVec_apply]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hx₁, hx₂, horth, mul_one, mul_zero, add_zero, mul_one]
  exact Real.cos_sq_add_sin_sq θ

/-- Identification of `twoTagCircleVec` with `multiTagVec` on a two-column matrix `X`. -/
theorem twoTagCircleVec_eq_multiTagVec {ℓ : ℕ} (X : Matrix (Fin ℓ) (Fin 2) ℝ) (θ : ℝ) :
    twoTagCircleVec (X.col 0) (X.col 1) θ = multiTagVec X ![Real.cos θ, Real.sin θ] := by
  ext c
  simp [twoTagCircleVec_apply, multiTagVec_apply, Fin.sum_univ_two, mul_comm]

/-- Near-field annihilation along the unit circle formed by the two columns of
`taggingNullMatrix G T i hs` when `s = 2`. -/
theorem taggingSubmatrix_mulVec_twoTagCircleVec_nullMatrix_eq_zero {b ℓ : ℕ}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (i : Fin b)
    {hs : 2 ≤ ℓ} (hrank : (taggingSubmatrix G T i).rank + 2 ≤ ℓ) (θ : ℝ) :
    taggingSubmatrix G T i *ᵥ
        twoTagCircleVec ((taggingNullMatrix G T i hs).col 0)
          ((taggingNullMatrix G T i hs).col 1) θ = 0 := by
  rw [twoTagCircleVec_eq_multiTagVec]
  exact taggingSubmatrix_mulVec_multiTagVec_eq_zero G T i hrank _

/-- Unit-norm preservation along the unit circle formed by the two columns of
`taggingNullMatrix G T i hs` when `s = 2`. -/
theorem normSq_twoTagCircleVec_nullMatrix_eq_one {b ℓ : ℕ}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) ℝ) (i : Fin b) (hs : 2 ≤ ℓ) (θ : ℝ) :
    ∑ c : Fin ℓ,
        (twoTagCircleVec ((taggingNullMatrix G T i hs).col 0)
          ((taggingNullMatrix G T i hs).col 1) θ c) ^ 2 = 1 := by
  rw [twoTagCircleVec_eq_multiTagVec]
  exact normSq_multiTagVec_taggingNullMatrix_eq_one G T i hs
    (by simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq])

end MultiTagParameterization

/-! ### 5. Concrete Non-Vacuity and Erratum Witnesses -/

section Witnesses

private lemma succAbove_fin4_one : (Fin.succAbove (1 : Fin 4)) = ![0, 2, 3] := by
  ext i
  fin_cases i <;> decide

private lemma succAbove_fin4_two : (Fin.succAbove (2 : Fin 4)) = ![0, 1, 3] := by
  ext i
  fin_cases i <;> decide

/-- Concrete `3 × 4` witness demonstrating that `cofactorNullVec M` is a nonzero null-space
vector (`M *ᵥ cofactorNullVec M = 0`), whereas omitting the alternating signs `(-1) ^ (c : ℕ)`
produces a vector `u c = (M.submatrix id (Fin.succAbove c)).det` with `M *ᵥ u ≠ 0`. -/
theorem exists_cofactorNullVec_ne_zero_and_unsigned_not_null :
    ∃ M : Matrix (Fin 3) (Fin 4) ℝ,
      cofactorNullVec M ≠ 0 ∧
      M *ᵥ cofactorNullVec M = 0 ∧
      (M *ᵥ fun c ↦ (M.submatrix id (Fin.succAbove c)).det) ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1
  have h3 : cofactorNullVec M 3 = -1 := by
    rw [cofactorNullVec_apply, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.succAbove_last,
      Fin.val_last, Matrix.det_fin_three]
    simp [M]
    norm_num
  have hne : cofactorNullVec M ≠ 0 := by
    intro h0
    have hval := congrFun h0 3
    rw [h3, Pi.zero_apply] at hval
    norm_num at hval
  have hunsigned : (M *ᵥ fun c ↦ (M.submatrix id (Fin.succAbove c)).det) ≠ 0 := by
    intro h0
    have hrow0 := congrFun h0 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.succAbove_zero,
      succAbove_fin4_one, succAbove_fin4_two, show (3 : Fin 4) = Fin.last 3 from rfl,
      Fin.succAbove_last, Matrix.det_fin_three, Matrix.submatrix_apply, id_eq,
      Pi.zero_apply] at hrow0
    norm_num [M] at hrow0
  exact ⟨M, hne, mulVec_cofactorNullVec M, hunsigned⟩

/-- Concrete `b = 8`, `s = 3` (`ℓ = 4`) witness on `oneDimNeighborGraph 8` at block `2`:
`T` has linearly independent columns (inhabiting `taggingGrassmannian` and
`taggingPluckerPoint`), `z = cofactorNullVec (T.submatrix ![1, 2, 3] id)` annihilates
`taggingSubmatrix`, every far-field projected tag is nonzero, and `1 ≤ aspectRatio`. -/
theorem exists_taggingPlucker_and_aspectRatio_witness :
    let G := oneDimNeighborGraph 8
    let T : Matrix (Fin 8) (Fin 4) ℝ := Matrix.of fun i c ↦
      if (i : ℕ) = (c : ℕ) + 1 then 1
      else if (c : ℕ) = 3 then 1
      else 0
    let ν : Fin 3 → Fin 8 := ![1, 2, 3]
    let z := cofactorNullVec (T.submatrix ν id)
    ∃ (hT : LinearIndependent ℝ T.col) (hF : (farField G 2).Nonempty),
      taggingSubmatrix G T 2 *ᵥ z = 0 ∧
      (∀ j ∈ farField G 2, projectedTags T z j ≠ 0) ∧
      1 ≤ aspectRatio G T z 2 hF ∧
      aspectRatio G T z 2 hF = 1 ∧
      taggingPluckerPoint T hT =
        Projectivization.mk ℝ (TauCeti.plucker Tᵀ)
          ((TauCeti.plucker_ne_zero_iff Tᵀ).2 hT) := by
  intro G T ν z
  have hsub_mat : ∀ f : Fin 3 → Fin 4,
      (T.submatrix ν id).submatrix id f = Matrix.of fun r c ↦ T (ν r) (f c) := fun _ ↦ rfl
  have hz0 : z 0 = 1 := by
    dsimp only [z]
    rw [cofactorNullVec_apply, Fin.succAbove_zero, hsub_mat, Matrix.det_fin_three]
    simp [ν, T]
  have hz1 : z 1 = 1 := by
    dsimp only [z]
    rw [cofactorNullVec_apply, succAbove_fin4_one, hsub_mat, Matrix.det_fin_three]
    simp [ν, T]
  have hz2 : z 2 = 1 := by
    dsimp only [z]
    rw [cofactorNullVec_apply, succAbove_fin4_two, hsub_mat, Matrix.det_fin_three]
    simp [ν, T]
  have hz3 : z 3 = -1 := by
    dsimp only [z]
    rw [cofactorNullVec_apply, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.succAbove_last,
      hsub_mat, Matrix.det_fin_three]
    simp [ν, T]
    norm_num
  have hz_eq : z = ![1, 1, 1, -1] := by
    funext c
    fin_cases c <;> simp [hz0, hz1, hz2, hz3]
  have hT : LinearIndependent ℝ T.col := by
    rw [Fintype.linearIndependent_iff]
    intro a ha c
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    have h3 := congrFun ha 3
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Pi.zero_apply, T] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    fin_cases c <;> (dsimp; linarith)
  have hF : (farField G 2).Nonempty := ⟨0, by simp [G, farField_oneDim_eight_two]⟩
  have hfar_val : ∀ j ∈ farField G 2, projectedTags T z j = -1 := by
    intro j hj
    rw [farField_oneDim_eight_two] at hj
    rw [projectedTags_def, hz_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, T]
      norm_num
  have hfar : ∀ j ∈ farField G 2, projectedTags T z j ≠ 0 := fun j hj ↦ by
    rw [hfar_val j hj]
    norm_num
  have haspect_one : aspectRatio G T z 2 hF = 1 :=
    (aspectRatio_eq_one_iff G T z 2 hF hfar).mpr
      ⟨1, zero_lt_one, fun j hj ↦ by rw [hfar_val j hj, abs_neg, abs_one]⟩
  refine ⟨hT, hF, ?_, hfar, one_le_aspectRatio G T z 2 hF hfar, haspect_one,
    taggingPluckerPoint_eq_mk T hT⟩
  refine taggingSubmatrix_mulVec_cofactorNullVec_eq_zero G T 2 ν fun q hq ↦ ?_
  rw [closedNeighbors_oneDim_eight_two] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

end Witnesses

end Papers.arxiv_2501_05528
