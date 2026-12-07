module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Vladislav Trifonov,
   Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets, "Deep Learning for Subspace
   Regression", arXiv:2509.23249 (v4), https://arxiv.org/abs/2509.23249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2509_23249.Defs

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Grassmann Geodesics and Frobenius Matrix Calculus Helpers

This module provides matrix calculus characterizations (`hasDerivWithinAt_matrix_iff`,
`contDiffOn_one_matrix_hasDerivWithinAt`), projector and Frobenius bounds
(`frobeniusSq_proj_embedding_le`, `frobeniusSq_proj_diff_le_of_matrix_diff`), and horizontal
SVD Grassmann geodesics (`GrassmannGeodesicCurve`, `IsGrassmannGeodesicAt`,
`exists_geodesic_of_horizontal`) used to formalize Lemma 1 (`GeodesicLemma.lean`) and
Theorem 2 (`SubspaceEmbedding.lean`) of Fanaskov et al., *Deep Learning for Subspace
Regression* (`arXiv:2509.23249v4`).

## Main declarations

* Matrix calculus and Frobenius helpers: `hasDerivWithinAt_matrix_iff`, `hasDerivAt_matrix_iff`,
  `hasDerivAt_matrix_deriv`, `hasDerivWithinAt_matrix_derivWithin`,
  `contDiffOn_one_matrix_hasDerivWithinAt`, `contDiffOn_one_matrix_continuousOn_derivWithin`,
  `hasDerivWithinAt_matrix_transpose`, `hasDerivWithinAt_matrix_mul`,
  `frobeniusSq_mul_orthogonal_right`, `frobeniusSq_orthogonal_compl_proj`,
  `frobeniusSq_proj_embedding_le`, `frobeniusSq_proj_diff_le_of_matrix_diff`.
* Horizontal SVD geodesics (`subreg.tex:429-491`): `GrassmannGeodesicCurve`,
  `grassmannGeodesicCurve_def`, `grassmannGeodesicCurve_self`, `IsGrassmannGeodesicAt`,
  `isGrassmannGeodesicAt_def`, `IsGrassmannGeodesicAt.contDiff`,
  `IsGrassmannGeodesicAt.transpose_mul_self`, `IsGrassmannGeodesicAt.transpose_mul_deriv`,
  `frobeniusSq_deriv_grassmannGeodesicCurve`, `IsGrassmannGeodesicAt.frobeniusSq_deriv`,
  `IsGrassmannGeodesicAt.frobeniusSq_deriv_eq_at`, `IsGrassmannGeodesicAt.geodesic_ode`,
  `exists_geodesic_of_horizontal`.

## Source correspondence

* Appendix B (`subreg.tex:429-491`): horizontal SVD geodesic formula and properties;
  Lemma 1 (`lemma1_geodesic_embedding`, `lemma1_constant_curve_counterexample`) is proved in
  `GeodesicLemma.lean`, and Theorem 2 (`exists_orthogonal_horizontalization`,
  `theorem2_subspace_embedding`, `theorem2_nonvacuity_witness`) is proved in
  `SubspaceEmbedding.lean`.

## Formalization notes

See `GeodesicLemma.lean`, `SubspaceEmbedding.lean`, and `README.md#formalization-notes` for the
Lemma 1 `≠ 0` condition fix and the PSD cross-term justification for `subreg.tex:479` (proved here
in `frobeniusSq_proj_embedding_le`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius
open Module Set

namespace Papers.arxiv_2509_23249

/-! ### 1. Matrix Calculus and Frobenius / Projector Helpers -/

section MatrixHelpers

private lemma continuous_finset_sum_real {m n ι : Type*}
    (s : Finset ι) (g : ι → Matrix m n ℝ → ℝ)
    (hg : ∀ i ∈ s, @Continuous (Matrix m n ℝ) ℝ instTopologicalSpaceMatrix _ (g i)) :
    @Continuous (Matrix m n ℝ) ℝ instTopologicalSpaceMatrix _ (fun B ↦ ∑ i ∈ s, g i B) := by
  classical
  let _ : TopologicalSpace (Matrix m n ℝ) := instTopologicalSpaceMatrix
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext B
    exact Finset.sum_insert ha

private lemma frobenius_top_eq_pi_top {m n : Type*} [Fintype m] [Fintype n] :
    (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceMatrix := by
  let gF : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let tF : TopologicalSpace (Matrix m n ℝ) := gF.toUniformSpace.toTopologicalSpace
  have hcomp : ∀ (i : m) (j : n), @Continuous (Matrix m n ℝ) ℝ tF _ (fun A ↦ A i j) := by
    intro i j
    rw [@Metric.continuous_iff (Matrix m n ℝ) ℝ gF.toPseudoMetricSpace _]
    intro A ε hε
    refine ⟨ε, hε, fun B hB ↦ ?_⟩
    rw [@SeminormedAddCommGroup.dist_eq _ gF.toSeminormedAddCommGroup] at hB
    have hba : (B - A) i j = B i j - A i j := rfl
    have hnorm : @norm (Matrix m n ℝ) gF.toNorm (B - A) < ε := by
      rw [← @norm_neg _ gF.toSeminormedAddCommGroup.toSeminormedAddGroup (B - A)]
      convert hB using 2
      ext r c
      simp [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]
      ring
    calc dist (B i j) (A i j) = ‖(B - A) i j‖ := by rw [Real.dist_eq, Real.norm_eq_abs, hba]
      _ ≤ @norm (Matrix m n ℝ) gF.toNorm (B - A) :=
          @Matrix.norm_apply_le_frobenius_norm m n ℝ _ _ _ (B - A) i j
      _ < ε := hnorm
  refine le_antisymm ?_ ?_
  · rw [← @continuous_id_iff_le _ tF instTopologicalSpaceMatrix]
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ hcomp i j
  · rw [← @continuous_id_iff_le _ instTopologicalSpaceMatrix tF,
      @continuous_iff_continuousAt _ _ instTopologicalSpaceMatrix tF]
    intro A
    rw [@Metric.continuousAt_iff' (Matrix m n ℝ) (Matrix m n ℝ)
      gF.toPseudoMetricSpace instTopologicalSpaceMatrix id A]
    intro ε hε
    have hcont : @Continuous (Matrix m n ℝ) ℝ instTopologicalSpaceMatrix _
        (fun B ↦ Real.sqrt (∑ i : m, ∑ j : n, (B i j - A i j) ^ 2)) := by
      refine Real.continuous_sqrt.comp (continuous_finset_sum_real Finset.univ _ fun i _ ↦ ?_)
      refine continuous_finset_sum_real Finset.univ _ fun j _ ↦ ?_
      have hcoord : @Continuous (Matrix m n ℝ) ℝ instTopologicalSpaceMatrix _ (fun B ↦ B i j) :=
        ((continuous_apply j).comp (continuous_apply i))
      exact (hcoord.sub continuous_const).pow 2
    have h0 : Real.sqrt (∑ i : m, ∑ j : n, (A i j - A i j) ^ 2) < ε := by simpa using hε
    refine Filter.Eventually.mono
      ((@isOpen_Iio ℝ _ _ _ _).preimage hcont |>.mem_nhds h0) fun B hB ↦ ?_
    have hdist : @dist (Matrix m n ℝ) gF.toPseudoMetricSpace.toDist B A =
        Real.sqrt (∑ i : m, ∑ j : n, (B i j - A i j) ^ 2) := by
      rw [@SeminormedAddCommGroup.dist_eq _ gF.toSeminormedAddCommGroup,
        ← Real.sqrt_sq (@norm_nonneg _ gF.toSeminormedAddCommGroup.toSeminormedAddGroup _),
        ← frobeniusSq_eq_frobenius_norm_sq, frobeniusSq_def]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_)
      simp [Matrix.add_apply, Matrix.neg_apply]; ring
    exact hdist ▸ hB

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [ha] using h1.add h2

private lemma hasDerivWithinAt_matrix_iff_frob {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    {cF : @ContinuousSMul ℝ (Matrix m n ℝ) _ _
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace} :
    @HasDerivWithinAt ℝ _ (Matrix m n ℝ) _ _
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace
      cF f f' s t ↔
      ∀ i j, HasDerivWithinAt (fun x ↦ f x i j) (f' i j) s t := by
  let gF : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let sF : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
  have hiff : @HasDerivWithinAt ℝ _ (Matrix m n ℝ) _ _ gF.toUniformSpace.toTopologicalSpace
      (by convert cF) f f' s t ↔
      Filter.Tendsto
        (fun x' ↦ ‖x' - t‖⁻¹ * @norm (Matrix m n ℝ) gF.toNorm (f x' - f t - (x' - t) • f'))
        (nhdsWithin t s) (nhds 0) :=
    @hasDerivWithinAt_iff_tendsto ℝ _ (Matrix m n ℝ) gF sF f f' t s
  rw [hiff]
  constructor
  · intro h i j
    rw [hasDerivWithinAt_iff_tendsto]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Filter.Eventually.of_forall fun x ↦ by positivity) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (@Matrix.norm_apply_le_frobenius_norm m n ℝ _ _ _ (f x - f t - (x - t) • f') i j)
      (by positivity)
  · intro h
    have hsq : ∀ i j, Filter.Tendsto
        (fun x' ↦ (‖x' - t‖⁻¹ * ‖f x' i j - f t i j - (x' - t) * f' i j‖) ^ 2)
        (nhdsWithin t s) (nhds 0) := by
      intro i j
      simpa using ((hasDerivWithinAt_iff_tendsto.mp (h i j)).pow 2)
    have hsum : Filter.Tendsto
        (fun x' ↦ Real.sqrt (∑ i : m, ∑ j : n,
          (‖x' - t‖⁻¹ * ‖f x' i j - f t i j - (x' - t) * f' i j‖) ^ 2))
        (nhdsWithin t s) (nhds 0) := by
      have ht := (tendsto_finset_sum_zero Finset.univ fun i _ ↦
        tendsto_finset_sum_zero Finset.univ fun j _ ↦ hsq i j).sqrt
      simpa using ht
    refine hsum.congr (fun x' ↦ Eq.symm ?_)
    have hn : 0 ≤ ‖x' - t‖⁻¹ := by positivity
    calc ‖x' - t‖⁻¹ * @norm (Matrix m n ℝ) gF.toNorm (f x' - f t - (x' - t) • f')
        = Real.sqrt (‖x' - t‖⁻¹ ^ 2) *
            Real.sqrt (@norm (Matrix m n ℝ) gF.toNorm (f x' - f t - (x' - t) • f') ^ 2) := by
          rw [Real.sqrt_sq hn,
            Real.sqrt_sq (@norm_nonneg _ gF.toSeminormedAddCommGroup.toSeminormedAddGroup _)]
      _ = Real.sqrt (‖x' - t‖⁻¹ ^ 2 * frobeniusSq (f x' - f t - (x' - t) • f')) := by
          rw [← Real.sqrt_mul (sq_nonneg _), frobeniusSq_eq_frobenius_norm_sq]
      _ = Real.sqrt (∑ i : m, ∑ j : n,
            (‖x' - t‖⁻¹ * ‖f x' i j - f t i j - (x' - t) * f' i j‖) ^ 2) := by
          rw [frobeniusSq_def, Finset.mul_sum]
          refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hij : (f x' - f t - (x' - t) • f') i j =
              f x' i j - f t i j - (x' - t) * f' i j := rfl
          rw [hij, mul_pow]
          simp only [Real.norm_eq_abs, sq_abs]

private lemma hasDerivWithinAt_matrix_top_iff_frob {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    {cF : @ContinuousSMul ℝ (Matrix m n ℝ) _ _
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace} :
    HasDerivWithinAt f f' s t ↔
      @HasDerivWithinAt ℝ _ (Matrix m n ℝ) _ _
        (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace
        cF f f' s t := by
  let gF : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let tF : TopologicalSpace (Matrix m n ℝ) := gF.toUniformSpace.toTopologicalSpace
  have ht : instTopologicalSpaceMatrix = tF := (@frobenius_top_eq_pi_top m n _ _).symm
  have hp : (PSigma.mk instTopologicalSpaceMatrix inferInstance :
      PSigma fun τ : TopologicalSpace (Matrix m n ℝ) ↦ @ContinuousSMul ℝ (Matrix m n ℝ) _ _ τ) =
      PSigma.mk tF cF :=
    PSigma.ext ht (Subsingleton.helim (congrArg _ ht) _ _)
  exact (congrArg (fun p ↦ @HasDerivWithinAt ℝ _ (Matrix m n ℝ) _ _ p.1 p.2 f f' s t) hp).to_iff

/-- Matrix-valued `HasDerivWithinAt` under the product topology is equivalent to entrywise
`HasDerivWithinAt`. -/
theorem hasDerivWithinAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔
      ∀ i j, HasDerivWithinAt (fun x ↦ f x i j) (f' i j) s t := by
  have _ := Fintype.ofFinite m
  have _ := Fintype.ofFinite n
  have cF : @ContinuousSMul ℝ (Matrix m n ℝ) _ _
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace :=
    (@frobenius_top_eq_pi_top m n _ _).symm ▸ (inferInstance : ContinuousSMul ℝ (Matrix m n ℝ))
  exact (@hasDerivWithinAt_matrix_top_iff_frob m n _ _ f f' s t cF).trans
    (@hasDerivWithinAt_matrix_iff_frob m n _ _ f f' s t cF)

/-- Matrix-valued `HasDerivAt` is equivalent to entrywise `HasDerivAt`. -/
theorem hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun x ↦ f x i j) (f' i j) t := by
  have h := @hasDerivWithinAt_matrix_iff m n _ _ f f' Set.univ t
  rw [HasDerivWithinAt, nhdsWithin_univ] at h
  exact h.trans (forall₂_congr fun _ _ ↦ hasDerivWithinAt_univ)

/-- `HasDerivAt f f' t` implies `deriv f t = f'` for matrix-valued curves. -/
theorem hasDerivAt_matrix_deriv {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    deriv f t = f' := by
  have _ := Fintype.ofFinite m
  have _ := Fintype.ofFinite n
  have hu : HasDerivWithinAt f f' Set.univ t := by
    rw [HasDerivWithinAt, nhdsWithin_univ]; exact h
  let gF : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let sF : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
  have cF : @ContinuousSMul ℝ (Matrix m n ℝ) _ _ gF.toUniformSpace.toTopologicalSpace :=
    (@frobenius_top_eq_pi_top m n _ _).symm ▸ (inferInstance : ContinuousSMul ℝ (Matrix m n ℝ))
  have hFu := (@hasDerivWithinAt_matrix_top_iff_frob m n _ _ f f' Set.univ t cF).mp hu
  have hF : @HasDerivAt ℝ _ (Matrix m n ℝ) _ _ gF.toUniformSpace.toTopologicalSpace _ f f' t :=
    (@hasDerivWithinAt_univ ℝ _ (Matrix m n ℝ) gF sF f f' t).mp (by convert hFu)
  have hd : @deriv ℝ _ (Matrix m n ℝ) _ _ gF.toUniformSpace.toTopologicalSpace f t = f' :=
    @HasDerivAt.deriv ℝ _ (Matrix m n ℝ) gF sF f f' t hF
  exact (@frobenius_top_eq_pi_top m n _ _) ▸ hd

/-- `HasDerivWithinAt f f' s t` on a `UniqueDiffWithinAt` set implies `derivWithin f s t = f'`. -/
theorem hasDerivWithinAt_matrix_derivWithin {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' s t) (hs : UniqueDiffWithinAt ℝ s t) :
    derivWithin f s t = f' := by
  have _ := Fintype.ofFinite m
  have _ := Fintype.ofFinite n
  let gF : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let sF : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
  have cF : @ContinuousSMul ℝ (Matrix m n ℝ) _ _ gF.toUniformSpace.toTopologicalSpace :=
    (@frobenius_top_eq_pi_top m n _ _).symm ▸ (inferInstance : ContinuousSMul ℝ (Matrix m n ℝ))
  have hF := (@hasDerivWithinAt_matrix_top_iff_frob m n _ _ f f' s t cF).mp h
  have hd : @derivWithin ℝ _ (Matrix m n ℝ) _ _ gF.toUniformSpace.toTopologicalSpace f s t = f' :=
    @HasDerivWithinAt.derivWithin ℝ _ (Matrix m n ℝ) gF sF f f' t s (by convert hF) hs
  exact (@frobenius_top_eq_pi_top m n _ _) ▸ hd

/-- A `C¹` matrix curve on a `UniqueDiffOn` set `s` satisfies
`HasDerivWithinAt f (derivWithin f s t) s t` at every `t ∈ s`. -/
theorem contDiffOn_one_matrix_hasDerivWithinAt {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ 1 f s) (hs : UniqueDiffOn ℝ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt f (derivWithin f s t) s t := by
  have hd : DifferentiableOn ℝ f s := ((contDiffOn_one_iff_derivWithin hs).mp hf).1
  have hF := (hd t ht).hasDerivWithinAt
  have hdeq : @derivWithin ℝ _ (Matrix m n ℝ) _ _
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace
      f s t = derivWithin f s t :=
    congrArg (fun τ ↦ @derivWithin ℝ _ (Matrix m n ℝ) _ _ τ f s t)
      (@frobenius_top_eq_pi_top m n _ _)
  have cF : @ContinuousSMul ℝ (Matrix m n ℝ) _ _
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace :=
    (@frobenius_top_eq_pi_top m n _ _).symm ▸ (inferInstance : ContinuousSMul ℝ (Matrix m n ℝ))
  have hF' : @HasDerivWithinAt ℝ _ (Matrix m n ℝ) _ _
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace
      cF f (derivWithin f s t) s t := by
    rw [← hdeq]
    convert hF
  exact (@hasDerivWithinAt_matrix_top_iff_frob m n _ _ f (derivWithin f s t) s t cF).mpr hF'

/-- The `derivWithin f s` of a `C¹` matrix curve on a `UniqueDiffOn` set `s` is `ContinuousOn`. -/
theorem contDiffOn_one_matrix_continuousOn_derivWithin {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ 1 f s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (derivWithin f s) s := by
  have hc := ((contDiffOn_one_iff_derivWithin hs).mp hf).2
  exact (@frobenius_top_eq_pi_top m n _ _) ▸ hc

/-- Transpose preserves `HasDerivWithinAt` for matrix-valued curves. -/
theorem hasDerivWithinAt_matrix_transpose {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun x ↦ (f x)ᵀ) f'ᵀ s t := by
  rw [hasDerivWithinAt_matrix_iff] at hf ⊢
  exact fun i j ↦ hf j i

/-- Product rule for `HasDerivWithinAt` of matrix-valued curves. -/
theorem hasDerivWithinAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {f' : Matrix l m ℝ}
    {g : ℝ → Matrix m n ℝ} {g' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun x ↦ f x * g x) (f' * g t + f t * g') s t := by
  rw [hasDerivWithinAt_matrix_iff] at hf hg ⊢
  intro i j
  have hsum : HasDerivWithinAt (∑ r : m, fun x ↦ f x i r * g x r j)
      (∑ r : m, (f' i r * g t r j + f t i r * g' r j)) s t :=
    HasDerivWithinAt.sum fun r _ ↦ (hf i r).mul (hg r j)
  convert hsum using 1
  · ext x; simp [Matrix.mul_apply, Finset.sum_apply]
  · simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

/-- Right multiplication by an orthogonal matrix preserves `frobeniusSq`. -/
theorem frobeniusSq_mul_orthogonal_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q * Qᵀ = 1) :
    frobeniusSq (A * Q) = frobeniusSq A := by
  rw [frobeniusSq_eq_trace_mul_transpose_self, frobeniusSq_eq_trace_mul_transpose_self,
    Matrix.transpose_mul, Matrix.mul_assoc A Q (Qᵀ * Aᵀ), ← Matrix.mul_assoc Q Qᵀ Aᵀ,
    hQ, Matrix.one_mul]

/-- Orthogonal projection `(1 - V * Vᵀ) * H` does not increase `frobeniusSq H`. -/
theorem frobeniusSq_orthogonal_compl_proj {n k : ℕ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : Vᵀ * V = 1) (H : Matrix (Fin n) (Fin k) ℝ) :
    frobeniusSq ((1 - V * Vᵀ) * H) ≤ frobeniusSq H := by
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - V * Vᵀ
  have hPT : Pᵀ = P := by simp [P, Matrix.transpose_sub, Matrix.transpose_mul]
  have hPV : P * V = 0 := by simp [P, Matrix.sub_mul, Matrix.mul_assoc, hV]
  have hP2 : P * P = P := by
    calc P * P = P * (1 - V * Vᵀ) := rfl
      _ = P - (P * V) * Vᵀ := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = P := by rw [hPV, Matrix.zero_mul, sub_zero]
  have htr : ((P * H)ᵀ * (P * H)).trace = (Hᵀ * P * H).trace := by
    rw [Matrix.transpose_mul, hPT, Matrix.mul_assoc Hᵀ P (P * H), ← Matrix.mul_assoc P P H,
      hP2, ← Matrix.mul_assoc]
  have hdiff : frobeniusSq H - frobeniusSq (P * H) = frobeniusSq (Vᵀ * H) := by
    rw [frobeniusSq_eq_trace_transpose_mul_self, frobeniusSq_eq_trace_transpose_mul_self]
    rw [frobeniusSq_eq_trace_transpose_mul_self, htr, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    have hsplit : Hᵀ * H - Hᵀ * P * H = Hᵀ * V * (Vᵀ * H) := by
      simp [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.trace_sub, hsplit, Matrix.mul_assoc Hᵀ V (Vᵀ * H)]
  linarith [frobeniusSq_nonneg (Vᵀ * H)]

/-- PSD projection inequality (`subreg.tex:479`): when `Z = W * M` with orthonormal `Z` and `W`,
`L_1(W, V) ≤ (1/2) ‖P_Z - P_V‖_F^2`. -/
theorem frobeniusSq_proj_embedding_le {n k r : ℕ}
    {V Z : Matrix (Fin n) (Fin k) ℝ} {W : Matrix (Fin n) (Fin r) ℝ}
    {M : Matrix (Fin r) (Fin k) ℝ}
    (hZ : Zᵀ * Z = 1) (hW : Wᵀ * W = 1) (hZW : Z = W * M) :
    (1 / 2 : ℝ) * frobeniusSq (W * Wᵀ - V * Vᵀ) - ((r : ℝ) - (k : ℝ)) / 2 ≤
      (1 / 2 : ℝ) * frobeniusSq (Z * Zᵀ - V * Vᵀ) := by
  let Q : Matrix (Fin n) (Fin n) ℝ := W * Wᵀ - Z * Zᵀ
  let D : Matrix (Fin n) (Fin n) ℝ := Z * Zᵀ - V * Vᵀ
  have hQT : Qᵀ = Q := by simp [Q, Matrix.transpose_sub, Matrix.transpose_mul]
  have hDT : Dᵀ = D := by simp [D, Matrix.transpose_sub, Matrix.transpose_mul]
  have hWZ : (W * Wᵀ) * (Z * Zᵀ) = Z * Zᵀ := by
    calc (W * Wᵀ) * (Z * Zᵀ) = W * (Wᵀ * W) * M * Zᵀ := by
          rw [hZW]; simp only [Matrix.mul_assoc]
      _ = Z * Zᵀ := by rw [hW, Matrix.mul_one, ← hZW]
  have hZW_proj : (Z * Zᵀ) * (W * Wᵀ) = Z * Zᵀ := by
    calc (Z * Zᵀ) * (W * Wᵀ) = ((W * Wᵀ) * (Z * Zᵀ))ᵀ := by simp [Matrix.transpose_mul]
      _ = (Z * Zᵀ)ᵀ := by rw [hWZ]
      _ = Z * Zᵀ := by simp [Matrix.transpose_mul]
  have hZZ : (Z * Zᵀ) * (Z * Zᵀ) = Z * Zᵀ := by
    rw [Matrix.mul_assoc Z Zᵀ (Z * Zᵀ), ← Matrix.mul_assoc Zᵀ Z Zᵀ, hZ, Matrix.one_mul]
  have hWW : (W * Wᵀ) * (W * Wᵀ) = W * Wᵀ := by
    rw [Matrix.mul_assoc W Wᵀ (W * Wᵀ), ← Matrix.mul_assoc Wᵀ W Wᵀ, hW, Matrix.one_mul]
  have hQ2 : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, hWW, hWZ, hZW_proj, hZZ]; abel
  have hQZ : Q * (Z * Zᵀ) = 0 := by simp only [Q, Matrix.sub_mul, hWZ, hZZ, sub_self]
  have htrQ : Q.trace = (r : ℝ) - (k : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm W Wᵀ, hW, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_mul_comm Z Zᵀ, hZ, Matrix.trace_one, Fintype.card_fin]
  have hsplit : W * Wᵀ - V * Vᵀ = Q + D := by simp [Q, D]
  have hnorm : frobeniusSq (Q + D) = frobeniusSq Q + frobeniusSq D + 2 * (Q * D).trace := by
    rw [frobeniusSq_eq_trace_transpose_mul_self, frobeniusSq_eq_trace_transpose_mul_self,
      frobeniusSq_eq_trace_transpose_mul_self, Matrix.transpose_add, hQT, hDT,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_mul_comm D Q]
    ring
  have hQnorm : frobeniusSq Q = (r : ℝ) - (k : ℝ) := by
    rw [frobeniusSq_eq_trace_transpose_mul_self, hQT, hQ2, htrQ]
  have hQD : (Q * D).trace = - frobeniusSq (Q * V) := by
    have hQD_eq : Q * D = -(Q * (V * Vᵀ)) := by simp [D, Matrix.mul_sub, hQZ]
    have htr : frobeniusSq (Q * V) = (Q * (V * Vᵀ)).trace := by
      calc frobeniusSq (Q * V)
          = ((Q * V)ᵀ * (Q * V)).trace := frobeniusSq_eq_trace_transpose_mul_self _
        _ = (Vᵀ * Q * (Q * V)).trace := by rw [Matrix.transpose_mul, hQT]
        _ = ((Q * V) * (Vᵀ * Q)).trace := Matrix.trace_mul_comm _ _
        _ = (Q * (V * Vᵀ) * Q).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * (Q * (V * Vᵀ))).trace := Matrix.trace_mul_comm _ _
        _ = ((Q * Q) * (V * Vᵀ)).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * (V * Vᵀ)).trace := by rw [hQ2]
    rw [hQD_eq, Matrix.trace_neg, htr]
  rw [hsplit, hnorm, hQnorm, hQD]
  linarith [frobeniusSq_nonneg (Q * V)]

/-- Projector-difference bound `‖Z Zᵀ - V Vᵀ‖_F^2 ≤ 4 k ‖Z - V‖_F^2` for orthonormal `Z, V`. -/
theorem frobeniusSq_proj_diff_le_of_matrix_diff {n k : ℕ}
    {Z V : Matrix (Fin n) (Fin k) ℝ} (hZ : Zᵀ * Z = 1) (hV : Vᵀ * V = 1) :
    frobeniusSq (Z * Zᵀ - V * Vᵀ) ≤ 4 * (k : ℝ) * frobeniusSq (Z - V) := by
  have hnorm_orth : ∀ M : Matrix (Fin n) (Fin k) ℝ,
      Mᵀ * M = 1 → ‖M‖ = Real.sqrt k := by
    intro M hM
    have hsq : ‖M‖ ^ 2 = (k : ℝ) := by
      rw [← frobeniusSq_eq_frobenius_norm_sq, frobeniusSq_eq_trace_transpose_mul_self, hM,
        Matrix.trace_one, Fintype.card_fin]
    exact ((Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg k) (norm_nonneg M)).mpr
      (by simpa [sq] using hsq.symm)).symm
  have hZnorm := hnorm_orth Z hZ
  have hVnorm := hnorm_orth V hV
  have hsplit : Z * Zᵀ - V * Vᵀ = (Z - V) * Zᵀ + V * (Z - V)ᵀ := by
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]; abel
  have hnorm_le : ‖Z * Zᵀ - V * Vᵀ‖ ≤ 2 * Real.sqrt k * ‖Z - V‖ := by
    calc ‖Z * Zᵀ - V * Vᵀ‖
        = ‖(Z - V) * Zᵀ + V * (Z - V)ᵀ‖ := by rw [hsplit]
      _ ≤ ‖(Z - V) * Zᵀ‖ + ‖V * (Z - V)ᵀ‖ := norm_add_le _ _
      _ ≤ ‖Z - V‖ * ‖Zᵀ‖ + ‖V‖ * ‖(Z - V)ᵀ‖ :=
          add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
      _ = 2 * Real.sqrt k * ‖Z - V‖ := by
          rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose, hZnorm, hVnorm]
          ring
  rw [frobeniusSq_eq_frobenius_norm_sq, frobeniusSq_eq_frobenius_norm_sq]
  calc ‖Z * Zᵀ - V * Vᵀ‖ ^ 2
      ≤ (2 * Real.sqrt k * ‖Z - V‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = 4 * (Real.sqrt k) ^ 2 * ‖Z - V‖ ^ 2 := by ring
    _ = 4 * (k : ℝ) * ‖Z - V‖ ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]

end MatrixHelpers

/-! ### 2. Horizontal SVD Geodesics on the Grassmannian -/

section Geodesics

/-- Explicit horizontal SVD geodesic curve in `ℝ^{n × k}` centered at `t₀`:
`A₀ * Y * diag(cos (σ_i (t - t₀))) * Yᵀ + U * diag(sin (σ_i (t - t₀))) * Yᵀ`. -/
noncomputable def GrassmannGeodesicCurve {n k : ℕ}
    (A₀ U : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin k → ℝ) (t₀ t : ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  A₀ * Y * Matrix.diagonal (fun i ↦ Real.cos (σ i * (t - t₀))) * Yᵀ +
    U * Matrix.diagonal (fun i ↦ Real.sin (σ i * (t - t₀))) * Yᵀ

/-- Definitional expansion of `GrassmannGeodesicCurve`. -/
theorem grassmannGeodesicCurve_def {n k : ℕ}
    (A₀ U : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin k → ℝ) (t₀ t : ℝ) :
    GrassmannGeodesicCurve A₀ U Y σ t₀ t =
      A₀ * Y * Matrix.diagonal (fun i ↦ Real.cos (σ i * (t - t₀))) * Yᵀ +
        U * Matrix.diagonal (fun i ↦ Real.sin (σ i * (t - t₀))) * Yᵀ := (rfl)

/-- Value of `GrassmannGeodesicCurve` at its center `t = t₀` when `Y * Yᵀ = 1`. -/
@[simp] theorem grassmannGeodesicCurve_self {n k : ℕ}
    (A₀ U : Matrix (Fin n) (Fin k) ℝ) {Y : Matrix (Fin k) (Fin k) ℝ} (hYY : Y * Yᵀ = 1)
    (σ : Fin k → ℝ) (t₀ : ℝ) :
    GrassmannGeodesicCurve A₀ U Y σ t₀ t₀ = A₀ := by
  rw [grassmannGeodesicCurve_def]
  simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero]
  have hd0 : Matrix.diagonal (fun _ : Fin k ↦ (0 : ℝ)) = 0 := Matrix.diagonal_zero
  rw [Matrix.diagonal_one, hd0, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    Matrix.mul_assoc, hYY, Matrix.mul_one]

/-- Predicate asserting that `A : ℝ → Matrix (Fin n) (Fin k) ℝ` is a horizontal SVD
Grassmann geodesic centered at `t₀`. -/
def IsGrassmannGeodesicAt {n k : ℕ} (t₀ : ℝ)
    (A : ℝ → Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∃ (A₀ U : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) (σ : Fin k → ℝ),
    A₀ᵀ * A₀ = 1 ∧
    Yᵀ * Y = 1 ∧ Y * Yᵀ = 1 ∧
    (∀ i, 0 ≤ σ i) ∧
    A₀ᵀ * U = 0 ∧
    (∀ i j, 0 < σ i → 0 < σ j → (Uᵀ * U) i j = if i = j then 1 else 0) ∧
    (∀ i, σ i = 0 → U.col i = 0) ∧
    (∀ t, A t = GrassmannGeodesicCurve A₀ U Y σ t₀ t)

/-- Definitional expansion of `IsGrassmannGeodesicAt`. -/
theorem isGrassmannGeodesicAt_def {n k : ℕ} (t₀ : ℝ)
    (A : ℝ → Matrix (Fin n) (Fin k) ℝ) :
    IsGrassmannGeodesicAt t₀ A ↔
      ∃ (A₀ U : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) (σ : Fin k → ℝ),
        A₀ᵀ * A₀ = 1 ∧ Yᵀ * Y = 1 ∧ Y * Yᵀ = 1 ∧ (∀ i, 0 ≤ σ i) ∧ A₀ᵀ * U = 0 ∧
        (∀ i j, 0 < σ i → 0 < σ j → (Uᵀ * U) i j = if i = j then 1 else 0) ∧
        (∀ i, σ i = 0 → U.col i = 0) ∧
        (∀ t, A t = GrassmannGeodesicCurve A₀ U Y σ t₀ t) :=
  Iff.rfl

private noncomputable def diagMulMap {n k : ℕ} (L : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin k) (Fin k) ℝ) :
    ((Fin k → ℝ) →L[ℝ] Matrix (Fin n) (Fin k) ℝ) :=
  let lin : (Fin k → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin k) ℝ :=
    { toFun := fun d ↦ L * Matrix.diagonal d * Yᵀ
      map_add' := fun d₁ d₂ ↦ by
        have hd : Matrix.diagonal (d₁ + d₂) = Matrix.diagonal d₁ + Matrix.diagonal d₂ := by
          ext i j
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply]
          split_ifs <;> ring
        rw [hd, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c d ↦ by
        rw [RingHom.id_apply, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul] }
  ⟨lin, lin.continuous_of_finiteDimensional⟩

private lemma grassmannGeodesicCurve_contDiff {n k : ℕ}
    (A₀ U : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin k → ℝ) (t₀ : ℝ) :
    ContDiff ℝ ⊤ (GrassmannGeodesicCurve A₀ U Y σ t₀) := by
  let L₁ := diagMulMap (A₀ * Y) Y
  let L₂ := diagMulMap U Y
  have hc : ContDiff ℝ ⊤ (fun t (i : Fin k) ↦ Real.cos (σ i * (t - t₀))) :=
    contDiff_pi.mpr fun i ↦ Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hs : ContDiff ℝ ⊤ (fun t (i : Fin k) ↦ Real.sin (σ i * (t - t₀))) :=
    contDiff_pi.mpr fun i ↦ Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hfun : GrassmannGeodesicCurve A₀ U Y σ t₀ =
      fun t ↦ L₁ (fun i ↦ Real.cos (σ i * (t - t₀))) +
        L₂ (fun i ↦ Real.sin (σ i * (t - t₀))) := by
    ext t i j
    simp [GrassmannGeodesicCurve, L₁, L₂, diagMulMap]
  rw [hfun]
  exact (L₁.contDiff.comp hc).add (L₂.contDiff.comp hs)

private lemma diag_sandwich_apply {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ) (r : Fin n) (c : Fin k) :
    (M * Matrix.diagonal d * Yᵀ) r c = ∑ i : Fin k, M r i * d i * Y c i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

private lemma grassmannGeodesicCurve_hasDerivAt {n k : ℕ}
    (A₀ U : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin k → ℝ) (t₀ t : ℝ) :
    HasDerivAt (GrassmannGeodesicCurve A₀ U Y σ t₀)
      (-(A₀ * Y * Matrix.diagonal (fun i ↦ σ i * Real.sin (σ i * (t - t₀))) * Yᵀ) +
        U * Matrix.diagonal (fun i ↦ σ i * Real.cos (σ i * (t - t₀))) * Yᵀ) t := by
  rw [hasDerivAt_matrix_iff]
  intro r c
  have hfn : (fun x ↦ GrassmannGeodesicCurve A₀ U Y σ t₀ x r c) =
      ∑ i : Fin k, fun x ↦
        (A₀ * Y) r i * Real.cos (σ i * (x - t₀)) * Y c i +
          U r i * Real.sin (σ i * (x - t₀)) * Y c i := by
    ext x
    rw [Finset.sum_apply, GrassmannGeodesicCurve, Matrix.add_apply,
      diag_sandwich_apply, diag_sandwich_apply, ← Finset.sum_add_distrib]
  rw [hfn]
  have hsum : HasDerivAt
      (∑ i : Fin k, fun x ↦
        (A₀ * Y) r i * Real.cos (σ i * (x - t₀)) * Y c i +
          U r i * Real.sin (σ i * (x - t₀)) * Y c i)
      (∑ i : Fin k,
        (-((A₀ * Y) r i * (σ i * Real.sin (σ i * (t - t₀))) * Y c i) +
          U r i * (σ i * Real.cos (σ i * (t - t₀))) * Y c i)) t := by
    refine HasDerivAt.sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun x ↦ σ i * (x - t₀)) (σ i) t :=
      (((hasDerivAt_id t).sub_const t₀).const_mul (σ i)).congr_deriv (by ring)
    have hcos := (Real.hasDerivAt_cos (σ i * (t - t₀))).comp t hlin
    have hsin := (Real.hasDerivAt_sin (σ i * (t - t₀))).comp t hlin
    have ht1 := ((hcos.const_mul ((A₀ * Y) r i)).mul_const (Y c i))
    have ht2 := ((hsin.const_mul (U r i)).mul_const (Y c i))
    exact (ht1.add ht2).congr_deriv (by ring)
  convert hsum using 1
  rw [Matrix.add_apply, Matrix.neg_apply, diag_sandwich_apply, diag_sandwich_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]

private lemma grassmannGeodesicCurve_hasSecondDerivAt {n k : ℕ}
    (A₀ U : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin k → ℝ) (t₀ t : ℝ) :
    HasDerivAt (deriv (GrassmannGeodesicCurve A₀ U Y σ t₀))
      (-(A₀ * Y * Matrix.diagonal (fun i ↦ σ i ^ 2 * Real.cos (σ i * (t - t₀))) * Yᵀ) -
        U * Matrix.diagonal (fun i ↦ σ i ^ 2 * Real.sin (σ i * (t - t₀))) * Yᵀ) t := by
  have hderiv : deriv (GrassmannGeodesicCurve A₀ U Y σ t₀) = fun x ↦
      -(A₀ * Y * Matrix.diagonal (fun i ↦ σ i * Real.sin (σ i * (x - t₀))) * Yᵀ) +
        U * Matrix.diagonal (fun i ↦ σ i * Real.cos (σ i * (x - t₀))) * Yᵀ :=
    funext fun x ↦ hasDerivAt_matrix_deriv (grassmannGeodesicCurve_hasDerivAt A₀ U Y σ t₀ x)
  rw [hderiv, hasDerivAt_matrix_iff]
  intro r c
  have hfn : (fun x ↦
      (-(A₀ * Y * Matrix.diagonal (fun i ↦ σ i * Real.sin (σ i * (x - t₀))) * Yᵀ) +
        U * Matrix.diagonal (fun i ↦ σ i * Real.cos (σ i * (x - t₀))) * Yᵀ) r c) =
      ∑ i : Fin k, fun x ↦
        -((A₀ * Y) r i * (σ i * Real.sin (σ i * (x - t₀))) * Y c i) +
          U r i * (σ i * Real.cos (σ i * (x - t₀))) * Y c i := by
    ext x
    rw [Finset.sum_apply, Matrix.add_apply, Matrix.neg_apply,
      diag_sandwich_apply, diag_sandwich_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [hfn]
  have hsum : HasDerivAt
      (∑ i : Fin k, fun x ↦
        -((A₀ * Y) r i * (σ i * Real.sin (σ i * (x - t₀))) * Y c i) +
          U r i * (σ i * Real.cos (σ i * (x - t₀))) * Y c i)
      (∑ i : Fin k,
        (-((A₀ * Y) r i * (σ i ^ 2 * Real.cos (σ i * (t - t₀))) * Y c i) -
          U r i * (σ i ^ 2 * Real.sin (σ i * (t - t₀))) * Y c i)) t := by
    refine HasDerivAt.sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun x ↦ σ i * (x - t₀)) (σ i) t :=
      (((hasDerivAt_id t).sub_const t₀).const_mul (σ i)).congr_deriv (by ring)
    have hsin := ((Real.hasDerivAt_sin (σ i * (t - t₀))).comp t hlin).const_mul (σ i)
    have hcos := ((Real.hasDerivAt_cos (σ i * (t - t₀))).comp t hlin).const_mul (σ i)
    have ht1 := ((hsin.const_mul ((A₀ * Y) r i)).mul_const (Y c i)).neg
    have ht2 := ((hcos.const_mul (U r i)).mul_const (Y c i))
    exact (ht1.add ht2).congr_deriv (by ring)
  convert hsum using 1
  rw [Matrix.sub_apply, Matrix.neg_apply, diag_sandwich_apply, diag_sandwich_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]

private lemma diagonal_mul_gram_mul_diagonal_eq {n k : ℕ}
    {U : Matrix (Fin n) (Fin k) ℝ} {σ : Fin k → ℝ}
    (hUU : ∀ i j, 0 < σ i → 0 < σ j → (Uᵀ * U) i j = if i = j then 1 else 0)
    (hσ : ∀ i, 0 ≤ σ i) (f g : Fin k → ℝ) (hf : ∀ i, σ i = 0 → f i = 0)
    (hg : ∀ i, σ i = 0 → g i = 0) :
    Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g =
      Matrix.diagonal (fun i ↦ f i * g i) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  by_cases hi : σ i = 0
  · rw [hf i hi, zero_mul, zero_mul]
    split_ifs with hij
    · subst hij; simp
    · rfl
  · have hip : 0 < σ i := lt_of_le_of_ne (hσ i) (Ne.symm hi)
    by_cases hj : σ j = 0
    · rw [hg j hj, mul_zero]
      split_ifs with hij
      · subst hij; exact (hi hj).elim
      · simp
    · have hjp : 0 < σ j := lt_of_le_of_ne (hσ j) (Ne.symm hj)
      rw [hUU i j hip hjp]
      split_ifs with hij
      · subst hij; simp
      · simp

private lemma gram_X_U {n k : ℕ} {A₀ U : Matrix (Fin n) (Fin k) ℝ} {Y : Matrix (Fin k) (Fin k) ℝ}
    (hA₀ : A₀ᵀ * A₀ = 1) (hYY' : Yᵀ * Y = 1) (hAU : A₀ᵀ * U = 0) :
    (A₀ * Y)ᵀ * (A₀ * Y) = 1 ∧ (A₀ * Y)ᵀ * U = 0 ∧ Uᵀ * (A₀ * Y) = 0 := by
  have hXX : (A₀ * Y)ᵀ * (A₀ * Y) = 1 := by
    calc (A₀ * Y)ᵀ * (A₀ * Y) = Yᵀ * (A₀ᵀ * A₀) * Y := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hA₀, Matrix.mul_one, hYY']
  have hXU : (A₀ * Y)ᵀ * U = 0 := by
    calc (A₀ * Y)ᵀ * U = Yᵀ * (A₀ᵀ * U) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hAU, Matrix.mul_zero]
  have hUX : Uᵀ * (A₀ * Y) = 0 := by
    calc Uᵀ * (A₀ * Y) = ((A₀ * Y)ᵀ * U)ᵀ := by simp [Matrix.transpose_mul]
      _ = 0 := by rw [hXU, Matrix.transpose_zero]
  exact ⟨hXX, hXU, hUX⟩

/-- Smoothness (`C^∞`) of any horizontal SVD Grassmann geodesic. -/
theorem IsGrassmannGeodesicAt.contDiff {n k : ℕ} {t₀ : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k) ℝ} (hA : IsGrassmannGeodesicAt t₀ A) :
    ContDiff ℝ ⊤ A := by
  rcases hA with ⟨A₀, U, Y, σ, _, _, _, _, _, _, _, hcurve⟩
  rw [show A = GrassmannGeodesicCurve A₀ U Y σ t₀ from funext hcurve]
  exact grassmannGeodesicCurve_contDiff A₀ U Y σ t₀

/-- Orthonormality `(A t)ᵀ * A t = 1` along any horizontal SVD Grassmann geodesic. -/
theorem IsGrassmannGeodesicAt.transpose_mul_self {n k : ℕ} {t₀ : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k) ℝ} (hA : IsGrassmannGeodesicAt t₀ A) (t : ℝ) :
    (A t)ᵀ * A t = 1 := by
  rcases hA with ⟨A₀, U, Y, σ, hA₀, hYY', hY'Y, hσ, hAU, hUU, _, hcurve⟩
  rw [hcurve t, grassmannGeodesicCurve_def]
  let c : Fin k → ℝ := fun i ↦ Real.cos (σ i * (t - t₀))
  let s : Fin k → ℝ := fun i ↦ Real.sin (σ i * (t - t₀))
  let X : Matrix (Fin n) (Fin k) ℝ := A₀ * Y
  obtain ⟨hXX, hXU, hUX⟩ := gram_X_U hA₀ hYY' hAU
  have hSS := diagonal_mul_gram_mul_diagonal_eq hUU hσ s s
    (fun i hi ↦ by simp [s, hi]) (fun i hi ↦ by simp [s, hi])
  have hcs : Matrix.diagonal (fun i ↦ c i * c i) + Matrix.diagonal (fun i ↦ s i * s i) = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · simpa [c, s, sq] using Real.cos_sq_add_sin_sq (σ i * (t - t₀))
    · simp
  calc (X * Matrix.diagonal c * Yᵀ + U * Matrix.diagonal s * Yᵀ)ᵀ *
        (X * Matrix.diagonal c * Yᵀ + U * Matrix.diagonal s * Yᵀ)
      = Y * (Matrix.diagonal c * (Xᵀ * X) * Matrix.diagonal c +
          Matrix.diagonal c * (Xᵀ * U) * Matrix.diagonal s +
          Matrix.diagonal s * (Uᵀ * X) * Matrix.diagonal c +
          Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s) * Yᵀ := by
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose]
        simp only [Matrix.add_mul, Matrix.mul_add]
        simp only [Matrix.mul_assoc]
        abel
    _ = Y * (Matrix.diagonal (fun i ↦ c i * c i) + Matrix.diagonal (fun i ↦ s i * s i)) * Yᵀ := by
        rw [hXX, Matrix.mul_one, hXU, Matrix.mul_zero, Matrix.zero_mul, add_zero, hUX,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, hSS, Matrix.diagonal_mul_diagonal]
    _ = 1 := by rw [hcs, Matrix.mul_one, hY'Y]

/-- Horizontality `(A t)ᵀ * deriv A t = 0` along any horizontal SVD Grassmann geodesic. -/
theorem IsGrassmannGeodesicAt.transpose_mul_deriv {n k : ℕ} {t₀ : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k) ℝ} (hA : IsGrassmannGeodesicAt t₀ A) (t : ℝ) :
    (A t)ᵀ * deriv A t = 0 := by
  rcases hA with ⟨A₀, U, Y, σ, hA₀, hYY', _, hσ, hAU, hUU, _, hcurve⟩
  rw [show A = GrassmannGeodesicCurve A₀ U Y σ t₀ from funext hcurve,
    hasDerivAt_matrix_deriv (grassmannGeodesicCurve_hasDerivAt A₀ U Y σ t₀ t),
    grassmannGeodesicCurve_def]
  let c : Fin k → ℝ := fun i ↦ Real.cos (σ i * (t - t₀))
  let s : Fin k → ℝ := fun i ↦ Real.sin (σ i * (t - t₀))
  let ss : Fin k → ℝ := fun i ↦ σ i * Real.sin (σ i * (t - t₀))
  let sc : Fin k → ℝ := fun i ↦ σ i * Real.cos (σ i * (t - t₀))
  let X : Matrix (Fin n) (Fin k) ℝ := A₀ * Y
  obtain ⟨hXX, hXU, hUX⟩ := gram_X_U hA₀ hYY' hAU
  have hSS := diagonal_mul_gram_mul_diagonal_eq hUU hσ s sc
    (fun i hi ↦ by simp [s, hi]) (fun i hi ↦ by simp [sc, hi])
  have hzero : -(Matrix.diagonal c * Matrix.diagonal ss) + Matrix.diagonal (fun i ↦ s i * sc i) =
      0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs
    · simp only [c, ss, s, sc]; ring
    · simp
  calc (X * Matrix.diagonal c * Yᵀ + U * Matrix.diagonal s * Yᵀ)ᵀ *
        (-(X * Matrix.diagonal ss * Yᵀ) + U * Matrix.diagonal sc * Yᵀ)
      = Y * (-(Matrix.diagonal c * (Xᵀ * X) * Matrix.diagonal ss) +
          Matrix.diagonal c * (Xᵀ * U) * Matrix.diagonal sc -
          Matrix.diagonal s * (Uᵀ * X) * Matrix.diagonal ss +
          Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal sc) * Yᵀ := by
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, sub_eq_add_neg]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul]
        simp only [Matrix.mul_assoc]
        abel
    _ = Y * (-(Matrix.diagonal c * Matrix.diagonal ss) +
          Matrix.diagonal (fun i ↦ s i * sc i)) * Yᵀ := by
        rw [hXX, Matrix.mul_one, hXU, Matrix.mul_zero, Matrix.zero_mul, add_zero, hUX,
          Matrix.mul_zero, Matrix.zero_mul, sub_zero, hSS]
    _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

private lemma deriv_transpose_mul_deriv_grassmannGeodesicCurve {n k : ℕ}
    {A₀ U : Matrix (Fin n) (Fin k) ℝ} {Y : Matrix (Fin k) (Fin k) ℝ} {σ : Fin k → ℝ}
    (hA₀ : A₀ᵀ * A₀ = 1) (hYY' : Yᵀ * Y = 1) (hAU : A₀ᵀ * U = 0)
    (hUU : ∀ i j, 0 < σ i → 0 < σ j → (Uᵀ * U) i j = if i = j then 1 else 0)
    (hσ : ∀ i, 0 ≤ σ i) (t₀ t : ℝ) :
    (deriv (GrassmannGeodesicCurve A₀ U Y σ t₀) t)ᵀ *
        deriv (GrassmannGeodesicCurve A₀ U Y σ t₀) t =
      Y * Matrix.diagonal (fun i ↦ σ i ^ 2) * Yᵀ := by
  rw [hasDerivAt_matrix_deriv (grassmannGeodesicCurve_hasDerivAt A₀ U Y σ t₀ t)]
  let ss : Fin k → ℝ := fun i ↦ σ i * Real.sin (σ i * (t - t₀))
  let sc : Fin k → ℝ := fun i ↦ σ i * Real.cos (σ i * (t - t₀))
  let X : Matrix (Fin n) (Fin k) ℝ := A₀ * Y
  obtain ⟨hXX, hXU, hUX⟩ := gram_X_U hA₀ hYY' hAU
  have hSC := diagonal_mul_gram_mul_diagonal_eq hUU hσ sc sc
    (fun i hi ↦ by simp [sc, hi]) (fun i hi ↦ by simp [sc, hi])
  have hsum : Matrix.diagonal (fun i ↦ ss i * ss i) + Matrix.diagonal (fun i ↦ sc i * sc i) =
      Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs
    · have h1 := Real.sin_sq_add_cos_sq (σ i * (t - t₀))
      calc ss i * ss i + sc i * sc i
          = σ i ^ 2 * (Real.sin (σ i * (t - t₀)) ^ 2 + Real.cos (σ i * (t - t₀)) ^ 2) := by
            simp only [ss, sc]; ring
        _ = σ i ^ 2 := by rw [h1, mul_one]
    · simp
  calc (-(X * Matrix.diagonal ss * Yᵀ) + U * Matrix.diagonal sc * Yᵀ)ᵀ *
        (-(X * Matrix.diagonal ss * Yᵀ) + U * Matrix.diagonal sc * Yᵀ)
      = Y * (Matrix.diagonal ss * (Xᵀ * X) * Matrix.diagonal ss -
          Matrix.diagonal ss * (Xᵀ * U) * Matrix.diagonal sc -
          Matrix.diagonal sc * (Uᵀ * X) * Matrix.diagonal ss +
          Matrix.diagonal sc * (Uᵀ * U) * Matrix.diagonal sc) * Yᵀ := by
        simp only [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.diagonal_transpose, sub_eq_add_neg]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg]
        simp only [Matrix.mul_assoc]
        abel
    _ = Y * (Matrix.diagonal (fun i ↦ ss i * ss i) +
          Matrix.diagonal (fun i ↦ sc i * sc i)) * Yᵀ := by
        rw [hXX, Matrix.mul_one, hXU, Matrix.mul_zero, Matrix.zero_mul, sub_zero, hUX,
          Matrix.mul_zero, Matrix.zero_mul, sub_zero, hSC, Matrix.diagonal_mul_diagonal]
    _ = Y * Matrix.diagonal (fun i ↦ σ i ^ 2) * Yᵀ := by rw [hsum]

/-- Constant speed formula for `GrassmannGeodesicCurve`:
`frobeniusSq (deriv (GrassmannGeodesicCurve A₀ U Y σ t₀) t) = ∑ i, σ i ^ 2`. -/
theorem frobeniusSq_deriv_grassmannGeodesicCurve {n k : ℕ}
    {A₀ U : Matrix (Fin n) (Fin k) ℝ} {Y : Matrix (Fin k) (Fin k) ℝ} {σ : Fin k → ℝ}
    (hA₀ : A₀ᵀ * A₀ = 1) (hYY' : Yᵀ * Y = 1) (hAU : A₀ᵀ * U = 0)
    (hUU : ∀ i j, 0 < σ i → 0 < σ j → (Uᵀ * U) i j = if i = j then 1 else 0)
    (hσ : ∀ i, 0 ≤ σ i) (t₀ t : ℝ) :
    frobeniusSq (deriv (GrassmannGeodesicCurve A₀ U Y σ t₀) t) = ∑ i : Fin k, σ i ^ 2 := by
  rw [frobeniusSq_eq_trace_transpose_mul_self,
    deriv_transpose_mul_deriv_grassmannGeodesicCurve hA₀ hYY' hAU hUU hσ t₀ t,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hYY', Matrix.one_mul, Matrix.trace_diagonal]

/-- Constant speed along any horizontal SVD Grassmann geodesic:
`frobeniusSq (deriv A t) = ∑ i, σ i ^ 2` for some nonnegative `σ`. -/
theorem IsGrassmannGeodesicAt.frobeniusSq_deriv {n k : ℕ} {t₀ : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k) ℝ} (hA : IsGrassmannGeodesicAt t₀ A) :
    ∃ σ : Fin k → ℝ, (∀ i, 0 ≤ σ i) ∧ ∀ t, frobeniusSq (deriv A t) = ∑ i : Fin k, σ i ^ 2 := by
  rcases hA with ⟨A₀, U, Y, σ, hA₀, hYY', _, hσ, hAU, hUU, _, hcurve⟩
  refine ⟨σ, hσ, fun t ↦ ?_⟩
  rw [show A = GrassmannGeodesicCurve A₀ U Y σ t₀ from funext hcurve]
  exact frobeniusSq_deriv_grassmannGeodesicCurve hA₀ hYY' hAU hUU hσ t₀ t

/-- Speed invariance along any horizontal SVD Grassmann geodesic:
`frobeniusSq (deriv A t) = frobeniusSq (deriv A t₀)`. -/
theorem IsGrassmannGeodesicAt.frobeniusSq_deriv_eq_at {n k : ℕ} {t₀ : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k) ℝ} (hA : IsGrassmannGeodesicAt t₀ A) (t : ℝ) :
    frobeniusSq (deriv A t) = frobeniusSq (deriv A t₀) := by
  obtain ⟨σ, _, hσ⟩ := hA.frobeniusSq_deriv
  rw [hσ t, hσ t₀]

/-- Geodesic ODE `deriv (deriv A) t = - A t * ((deriv A t)ᵀ * deriv A t)` satisfied by every
horizontal SVD Grassmann geodesic. -/
theorem IsGrassmannGeodesicAt.geodesic_ode {n k : ℕ} {t₀ : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k) ℝ} (hA : IsGrassmannGeodesicAt t₀ A) (t : ℝ) :
    deriv (deriv A) t = - A t * ((deriv A t)ᵀ * deriv A t) := by
  rcases hA with ⟨A₀, U, Y, σ, hA₀, hYY', _, hσ, hAU, hUU, _, hcurve⟩
  rw [show A = GrassmannGeodesicCurve A₀ U Y σ t₀ from funext hcurve,
    hasDerivAt_matrix_deriv (grassmannGeodesicCurve_hasSecondDerivAt A₀ U Y σ t₀ t),
    deriv_transpose_mul_deriv_grassmannGeodesicCurve hA₀ hYY' hAU hUU hσ t₀ t,
    grassmannGeodesicCurve_def]
  have hD : Matrix.diagonal (fun i ↦ σ i ^ 2 * Real.cos (σ i * (t - t₀))) =
      Matrix.diagonal (fun i ↦ Real.cos (σ i * (t - t₀))) *
        Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  have hD2 : Matrix.diagonal (fun i ↦ σ i ^ 2 * Real.sin (σ i * (t - t₀))) =
      Matrix.diagonal (fun i ↦ Real.sin (σ i * (t - t₀))) *
        Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  rw [hD, hD2]
  simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Yᵀ Y, hYY', Matrix.one_mul]
  abel

/-- Existence of a horizontal SVD Grassmann geodesic centered at `t₀` passing through `A₀`
with prescribed horizontal initial velocity `H` (`A₀ᵀ * H = 0`), constructed via the ordered
thin SVD of `H`. -/
theorem exists_geodesic_of_horizontal {n k : ℕ}
    (A₀ H : Matrix (Fin n) (Fin k) ℝ) (hA₀ : A₀ᵀ * A₀ = 1) (hH : A₀ᵀ * H = 0) (t₀ : ℝ) :
    ∃ Z : ℝ → Matrix (Fin n) (Fin k) ℝ,
      IsGrassmannGeodesicAt t₀ Z ∧ Z t₀ = A₀ ∧ deriv Z t₀ = H := by
  have hk : k ≤ n := by
    have hr := rank_eq_of_transpose_mul_self_eq_one hA₀
    simpa [hr] using Matrix.rank_le_height A₀
  obtain ⟨D₀, hD₀⟩ := Matrix.exists_orderedThinSVD H
  let D : Matrix.CompactSVD n k k := D₀.castRank (min_eq_right hk)
  have hD : D.IsCompactSVD H := hD₀.1.castRank (min_eq_right hk)
  have hDU_orth : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hDV_orth : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hDV_right : D.V * D.Vᵀ = 1 := mul_eq_one_comm.mp hDV_orth
  let U : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun r i ↦ if D.s i = 0 then 0 else D.U r i
  have hAU : A₀ᵀ * U = 0 := by
    ext j i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    by_cases hsi : D.s i = 0
    · exact Finset.sum_eq_zero fun r _ ↦ by simp [U, hsi]
    · have hv := congrFun (congrArg (A₀ᵀ *ᵥ ·) (hD.mulVec_col_V i)) j
      have hv0 : (A₀ᵀ *ᵥ (H *ᵥ fun r ↦ D.V r i)) j = 0 := by
        rw [Matrix.mulVec_mulVec, hH, Matrix.zero_mulVec, Pi.zero_apply]
      rw [hv0, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hv
      have hdot : (∑ r : Fin n, A₀ r j * D.U r i) = 0 :=
        (mul_eq_zero.mp hv.symm).resolve_left hsi
      exact (Finset.sum_congr rfl fun r _ ↦ by simp [U, hsi]).trans hdot
  have hUU : ∀ i j, 0 < D.s i → 0 < D.s j → (Uᵀ * U) i j = if i = j then 1 else 0 := by
    intro i j hi hj
    have hdot := congrFun (congrFun hDU_orth i) j
    simpa [U, hi.ne', hj.ne', Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      using hdot
  have hUzero : ∀ i, D.s i = 0 → U.col i = 0 := fun i hi ↦ by ext r; simp [U, hi]
  have hHeval : U * Matrix.diagonal D.s * D.Vᵀ = H := by
    rw [hD.2.2.2, Matrix.CompactSVD.eval_def]
    ext r c
    rw [diag_sandwich_apply, diag_sandwich_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hsi : D.s i = 0
    · simp [U, hsi]
    · simp [U, hsi]
  let Z : ℝ → Matrix (Fin n) (Fin k) ℝ := GrassmannGeodesicCurve A₀ U D.V D.s t₀
  refine ⟨Z, ⟨A₀, U, D.V, D.s, hA₀, hDV_orth, hDV_right, hD.2.2.1, hAU, hUU, hUzero,
    fun _ ↦ rfl⟩, grassmannGeodesicCurve_self A₀ U hDV_right D.s t₀, ?_⟩
  dsimp only [Z]
  rw [hasDerivAt_matrix_deriv (grassmannGeodesicCurve_hasDerivAt A₀ U D.V D.s t₀ t₀)]
  have hs0 : Matrix.diagonal (fun i ↦ D.s i * Real.sin (D.s i * (t₀ - t₀))) = 0 := by
    ext i j; simp [Matrix.diagonal_apply]
  have hc1 : Matrix.diagonal (fun i ↦ D.s i * Real.cos (D.s i * (t₀ - t₀))) =
      Matrix.diagonal D.s := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [hs0, hc1, Matrix.mul_zero, Matrix.zero_mul, neg_zero, zero_add, hHeval]

end Geodesics

end Papers.arxiv_2509_23249
