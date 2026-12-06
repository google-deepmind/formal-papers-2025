module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Sha Wu,
   "Spectrality of a measure consisting of two line segments", arXiv:2501.11367,
   https://arxiv.org/abs/2501.11367, DOI: https://doi.org/10.1007/s00041-025-10212-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Multidim.Basic
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Orthogonal Line Projections and Line Spectra

Orthogonal projections of planar Borel probability measures onto lines through the origin and the
equivalence between having a spectrum contained in a line $L = \mathbb{R} u$ ($\|u\| = 1$) and
spectrality of the projected one-dimensional measure $\pi_L \rho$, assuming $\pi_L$ is
$\rho$-almost everywhere injective.

## Main declarations

* `Papers.arxiv_2501_11367.projLine`, `Papers.arxiv_2501_11367.projLine_def`,
  `Papers.arxiv_2501_11367.continuous_projLine`, `Papers.arxiv_2501_11367.measurable_projLine`:
  orthogonal coordinate projection $v \mapsto \langle u, v \rangle$ onto the line spanned by $u$.
* `Papers.arxiv_2501_11367.projMeasure`, `Papers.arxiv_2501_11367.projMeasure_def`,
  `Papers.arxiv_2501_11367.projMeasure_apply`,
  `Papers.arxiv_2501_11367.isFiniteMeasure_projMeasure`,
  `Papers.arxiv_2501_11367.isProbabilityMeasure_projMeasure`:
  projected Borel measure $\pi_L \rho$ on $\mathbb{R}$.
* `Papers.arxiv_2501_11367.fourierMeasureReal`,
  `Papers.arxiv_2501_11367.fourierMeasureReal_def`,
  `Papers.arxiv_2501_11367.fourierMeasureReal_eq_fourierMeasure`,
  `Papers.arxiv_2501_11367.fourierMeasureReal_projMeasure`:
  one-dimensional measure Fourier transform on $\mathbb{R}$, bridged to
  `MeasureTheory.fourierMeasure` via `Gabor.realEquivEuclideanFinOne` and pulled back along
  `projMeasure`.
* `Papers.arxiv_2501_11367.IsSpectralPairReal`,
  `Papers.arxiv_2501_11367.isSpectralPairReal_def`,
  `Papers.arxiv_2501_11367.isSpectralPairReal_iff`,
  `Papers.arxiv_2501_11367.IsSpectralPairReal.isProbabilityMeasure`,
  `Papers.arxiv_2501_11367.IsSpectralPairReal.countable`,
  `Papers.arxiv_2501_11367.spectralSumReal`, `Papers.arxiv_2501_11367.spectralSumReal_def`,
  `Papers.arxiv_2501_11367.spectralSumReal_eq_spectralSum`,
  `Papers.arxiv_2501_11367.isSpectralPairReal_iff_spectralSumReal_eq_one`,
  `Papers.arxiv_2501_11367.isSpectralPairReal_iff_exists_hilbertBasis`:
  one-dimensional spectral pairs on $\mathbb{R}$, Parseval-sum characterization, and direct
  $L^2(\nu)$ `HilbertBasis` characterization.
* `Papers.arxiv_2501_11367.isSpectralPair_image_smul_iff_isSpectralPairReal_of_ae_inj`:
  general $\rho$-a.e. injective projection criterion for line spectra of planar Borel probability
  measures.
* `Papers.arxiv_2501_11367.isSpectralPair_image_smul_iff_isSpectralPairReal`:
  line-spectrum projection equivalence for planar Borel probability measures supported on a finite
  union of line segments.

## Source correspondence

* `sticks.tex`:
  * Section 1.2 (lines 295–301): `projLine`, `projMeasure`, `fourierMeasureReal_projMeasure`.
  * `\label{th:projections}` (lines 308–312) and Section `\label{s:projections}` (lines 418–433):
    `isSpectralPair_image_smul_iff_isSpectralPairReal_of_ae_inj` and
    `isSpectralPair_image_smul_iff_isSpectralPairReal`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_11367

/-! ### 1. Orthogonal projection onto a line and 1D Fourier transform -/

section LineProjection

/-- Orthogonal coordinate projection `v ↦ ⟪u, v⟫_ℝ` onto the line spanned by `u`. -/
@[expose] def projLine (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪u, v⟫_ℝ

lemma projLine_def (u v : EuclideanSpace ℝ (Fin 2)) : projLine u v = ⟪u, v⟫_ℝ := rfl

@[simp, grind =] lemma projLine_zero_right (u : EuclideanSpace ℝ (Fin 2)) :
    projLine u 0 = 0 := by simp [projLine_def]

@[simp, grind =] lemma projLine_zero_left (v : EuclideanSpace ℝ (Fin 2)) :
    projLine 0 v = 0 := by simp [projLine_def]

@[simp, grind =] lemma projLine_add_right (u v w : EuclideanSpace ℝ (Fin 2)) :
    projLine u (v + w) = projLine u v + projLine u w := by simp [projLine_def, inner_add_right]

@[simp, grind =] lemma projLine_sub_right (u v w : EuclideanSpace ℝ (Fin 2)) :
    projLine u (v - w) = projLine u v - projLine u w := by simp [projLine_def, inner_sub_right]

@[simp, grind =] lemma projLine_neg_right (u v : EuclideanSpace ℝ (Fin 2)) :
    projLine u (-v) = -projLine u v := by simp [projLine_def]

@[simp, grind =] lemma projLine_smul_right (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    projLine u (c • v) = c * projLine u v := by simp [projLine_def, real_inner_smul_right]

@[simp, grind =] lemma projLine_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    projLine (c • u) v = c * projLine u v := by simp [projLine_def, real_inner_smul_left]

lemma projLine_self (u : EuclideanSpace ℝ (Fin 2)) : projLine u u = ‖u‖ ^ 2 := by
  rw [projLine_def, real_inner_self_eq_norm_sq]

lemma projLine_self_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    projLine u u = 1 := by simp [projLine_self, hu]

@[fun_prop] lemma continuous_projLine (u : EuclideanSpace ℝ (Fin 2)) : Continuous (projLine u) := by
  unfold projLine; fun_prop

@[fun_prop] lemma measurable_projLine (u : EuclideanSpace ℝ (Fin 2)) : Measurable (projLine u) :=
  (continuous_projLine u).measurable

/-- Pushforward of a planar Borel measure `ρ` under the orthogonal projection `projLine u`. -/
@[expose] def projMeasure (u : EuclideanSpace ℝ (Fin 2))
    (ρ : Measure (EuclideanSpace ℝ (Fin 2))) : Measure ℝ :=
  ρ.map (projLine u)

lemma projMeasure_def (u : EuclideanSpace ℝ (Fin 2))
    (ρ : Measure (EuclideanSpace ℝ (Fin 2))) :
    projMeasure u ρ = ρ.map (projLine u) := rfl

lemma projMeasure_apply (u : EuclideanSpace ℝ (Fin 2))
    (ρ : Measure (EuclideanSpace ℝ (Fin 2))) {s : Set ℝ} (hs : MeasurableSet s) :
    projMeasure u ρ s = ρ (projLine u ⁻¹' s) := by
  rw [projMeasure_def, Measure.map_apply (measurable_projLine u) hs]

/-- Pushforward along `projLine u` preserves finiteness of a measure. -/
lemma isFiniteMeasure_projMeasure (u : EuclideanSpace ℝ (Fin 2))
    (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (projMeasure u ρ) := by
  rw [projMeasure_def]; infer_instance

/-- Pushforward along `projLine u` of a probability measure is a probability measure. -/
lemma isProbabilityMeasure_projMeasure (u : EuclideanSpace ℝ (Fin 2))
    (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [hρ : IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (projMeasure u ρ) := by
  rw [projMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_projLine u).aemeasurable).mpr hρ

/-- One-dimensional measure Fourier transform on `ℝ`:
`fourierMeasureReal ν ξ = ∫ x, exp (-2πi ξ x) ∂ν`. -/
@[expose] def fourierMeasureReal (ν : Measure ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * x : ℂ)) ∂ν

lemma fourierMeasureReal_def (ν : Measure ℝ) (ξ : ℝ) :
    fourierMeasureReal ν ξ =
      ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * x : ℂ)) ∂ν := rfl

private lemma inner_realEquivEuclideanFinOne (ξ x : ℝ) :
    ⟪Gabor.realEquivEuclideanFinOne ξ, Gabor.realEquivEuclideanFinOne x⟫_ℝ = ξ * x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp [mul_comm]

private lemma expChar_realEquivEuclideanFinOne (ξ x : ℝ) :
    expChar (Gabor.realEquivEuclideanFinOne ξ) (Gabor.realEquivEuclideanFinOne x) =
      Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * x : ℂ)) := by
  rw [expChar_def, inner_realEquivEuclideanFinOne]; push_cast; rfl

private lemma measurable_expCharReal (ξ : ℝ) :
    Measurable fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * x : ℂ)) := by
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * x : ℂ)) := by
    fun_prop
  exact hcont.measurable

/-- Bridge identifying the one-dimensional `fourierMeasureReal ν ξ` with `fourierMeasure` on
`EuclideanSpace ℝ (Fin 1)` via `Gabor.realEquivEuclideanFinOne`. -/
lemma fourierMeasureReal_eq_fourierMeasure (ν : Measure ℝ) (ξ : ℝ) :
    fourierMeasureReal ν ξ =
      fourierMeasure (ν.map Gabor.realEquivEuclideanFinOne) (Gabor.realEquivEuclideanFinOne ξ) := by
  rw [fourierMeasureReal_def, fourierMeasure_def,
    integral_map Gabor.realEquivEuclideanFinOne.continuous.measurable.aemeasurable
      (measurable_expChar (Gabor.realEquivEuclideanFinOne ξ)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
  exact (expChar_realEquivEuclideanFinOne ξ x).symm

/-- The Fourier transform of the projected measure `projMeasure u ρ` at `ξ : ℝ` equals the
planar Fourier transform `fourierMeasure ρ (ξ • u)`. -/
lemma fourierMeasureReal_projMeasure (u : EuclideanSpace ℝ (Fin 2))
    (ρ : Measure (EuclideanSpace ℝ (Fin 2))) (ξ : ℝ) :
    fourierMeasureReal (projMeasure u ρ) ξ = fourierMeasure ρ (ξ • u) := by
  rw [fourierMeasureReal_def, projMeasure_def, fourierMeasure_def,
    integral_map (measurable_projLine u).aemeasurable
      (measurable_expCharReal ξ).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all ρ fun v ↦ ?_)
  change Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * projLine u v : ℂ)) = expChar (ξ • u) v
  rw [expChar_def, real_inner_smul_left, ← projLine_def]
  push_cast; rfl

end LineProjection

/-! ### 2. One-dimensional real spectral pairs -/

section SpectralPairReal

/-- A Borel measure `ν` on `ℝ` and subset `Λ ⊆ ℝ` form a real spectral pair when their images
under `Gabor.realEquivEuclideanFinOne` form a spectral pair on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def IsSpectralPairReal (ν : Measure ℝ) (Λ : Set ℝ) : Prop :=
  IsSpectralPair (ν.map Gabor.realEquivEuclideanFinOne) (Gabor.realEquivEuclideanFinOne '' Λ)

lemma isSpectralPairReal_def (ν : Measure ℝ) (Λ : Set ℝ) :
    IsSpectralPairReal ν Λ =
      IsSpectralPair (ν.map Gabor.realEquivEuclideanFinOne)
        (Gabor.realEquivEuclideanFinOne '' Λ) := rfl

@[simp, grind =] lemma isSpectralPairReal_iff {ν : Measure ℝ} {Λ : Set ℝ} :
    IsSpectralPairReal ν Λ ↔
      IsSpectralPair (ν.map Gabor.realEquivEuclideanFinOne)
        (Gabor.realEquivEuclideanFinOne '' Λ) := Iff.rfl

/-- Any measure appearing in a real spectral pair is a probability measure. -/
lemma IsSpectralPairReal.isProbabilityMeasure {ν : Measure ℝ} {Λ : Set ℝ}
    (h : IsSpectralPairReal ν Λ) : IsProbabilityMeasure ν :=
  (Measure.isProbabilityMeasure_map_iff
    Gabor.realEquivEuclideanFinOne.continuous.measurable.aemeasurable).mp
    (IsSpectralPair.isProbabilityMeasure h)

/-- Any spectrum in a real spectral pair is countable. -/
lemma IsSpectralPairReal.countable {ν : Measure ℝ} {Λ : Set ℝ}
    (h : IsSpectralPairReal ν Λ) : Λ.Countable :=
  Set.countable_of_injective_of_countable_image
    Gabor.realEquivEuclideanFinOne.injective.injOn (IsSpectralPair.countable h)

/-- The one-dimensional Parseval sum `∑' l : Λ, ‖fourierMeasureReal ν (ξ + l)‖ ^ 2`. -/
@[expose] def spectralSumReal (ν : Measure ℝ) (Λ : Set ℝ) (ξ : ℝ) : ℝ :=
  ∑' l : Λ, ‖fourierMeasureReal ν (ξ + l.1)‖ ^ 2

lemma spectralSumReal_def (ν : Measure ℝ) (Λ : Set ℝ) (ξ : ℝ) :
    spectralSumReal ν Λ ξ = ∑' l : Λ, ‖fourierMeasureReal ν (ξ + l.1)‖ ^ 2 := rfl

@[simp] lemma spectralSumReal_empty (ν : Measure ℝ) (ξ : ℝ) :
    spectralSumReal ν ∅ ξ = 0 := by simp [spectralSumReal_def]

lemma spectralSumReal_nonneg (ν : Measure ℝ) (Λ : Set ℝ) (ξ : ℝ) :
    0 ≤ spectralSumReal ν Λ ξ := tsum_nonneg fun _ ↦ sq_nonneg _

/-- Identification of `spectralSumReal` with `spectralSum` under
`Gabor.realEquivEuclideanFinOne`. -/
lemma spectralSumReal_eq_spectralSum (ν : Measure ℝ) (Λ : Set ℝ) (ξ : ℝ) :
    spectralSumReal ν Λ ξ =
      spectralSum (ν.map Gabor.realEquivEuclideanFinOne)
        (Gabor.realEquivEuclideanFinOne '' Λ) (Gabor.realEquivEuclideanFinOne ξ) := by
  rw [spectralSumReal_def, spectralSum_def]
  let e : Λ ≃ ↥(Gabor.realEquivEuclideanFinOne '' Λ) :=
    Equiv.Set.image Gabor.realEquivEuclideanFinOne Λ Gabor.realEquivEuclideanFinOne.injective
  rw [← e.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  have harg : Gabor.realEquivEuclideanFinOne ξ + (e l).1 =
      Gabor.realEquivEuclideanFinOne (ξ + l.1) := by
    change Gabor.realEquivEuclideanFinOne ξ + Gabor.realEquivEuclideanFinOne l.1 =
      Gabor.realEquivEuclideanFinOne (ξ + l.1)
    exact (map_add Gabor.realEquivEuclideanFinOne ξ l.1).symm
  rw [harg, ← fourierMeasureReal_eq_fourierMeasure]

/-- One-dimensional Jorgensen–Pedersen criterion: `(ν, Λ)` is a real spectral pair if and only
if `spectralSumReal ν Λ ξ = 1` for every `ξ : ℝ`. -/
theorem isSpectralPairReal_iff_spectralSumReal_eq_one (ν : Measure ℝ) [hν : IsProbabilityMeasure ν]
    (Λ : Set ℝ) :
    IsSpectralPairReal ν Λ ↔ ∀ ξ : ℝ, spectralSumReal ν Λ ξ = 1 := by
  have : IsProbabilityMeasure (ν.map Gabor.realEquivEuclideanFinOne) :=
    (Measure.isProbabilityMeasure_map_iff
      Gabor.realEquivEuclideanFinOne.continuous.measurable.aemeasurable).mpr hν
  rw [isSpectralPairReal_iff, isSpectralPair_iff_spectralSum_eq_one]
  refine ⟨fun h ξ ↦ ?_, fun h ξ ↦ ?_⟩
  · rw [spectralSumReal_eq_spectralSum]
    exact h (Gabor.realEquivEuclideanFinOne ξ)
  · have hξ : Gabor.realEquivEuclideanFinOne (Gabor.realEquivEuclideanFinOne.symm ξ) = ξ :=
      Gabor.realEquivEuclideanFinOne.apply_symm_apply ξ
    rw [← hξ, ← spectralSumReal_eq_spectralSum]
    exact h (Gabor.realEquivEuclideanFinOne.symm ξ)

private def hilbertBasisMap {ι₁ ι₂ E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (e : ι₂ ≃ ι₁) (b : HilbertBasis ι₁ ℂ E₁) : HilbertBasis ι₂ ℂ E₂ :=
  let v : ι₂ → E₂ := fun i ↦ U (b (e i))
  have horth : Orthonormal ℂ v := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    have hb : ⟪b (e i), b (e j)⟫_ℂ = if e i = e j then 1 else 0 :=
      (orthonormal_iff_ite.mp b.orthonormal) (e i) (e j)
    simpa only [v, U.inner_map_map, e.injective.eq_iff] using hb
  have hdense : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    have hrange : Set.range v = U.toLinearMap '' Set.range (b : ι₁ → E₁) := by
      have hcomp : Set.range (fun i ↦ b (e i)) = Set.range (b : ι₁ → E₁) :=
        e.surjective.range_comp b
      change Set.range (U.toLinearMap ∘ fun i ↦ b (e i)) =
        U.toLinearMap '' Set.range (b : ι₁ → E₁)
      rw [Set.range_comp, hcomp]
    have hspan : Submodule.span ℂ (Set.range v) =
        (Submodule.span ℂ (Set.range (b : ι₁ → E₁))).map U.toLinearMap := by
      rw [hrange, Submodule.map_span]
    rw [hspan]
    intro y _
    have hy : U.symm y ∈ (Submodule.span ℂ (Set.range (b : ι₁ → E₁))).topologicalClosure := by
      rw [b.dense_span]; trivial
    have hmem := image_closure_subset_closure_image U.continuous (Set.mem_image_of_mem U hy)
    rw [U.apply_symm_apply] at hmem
    exact hmem
  HilbertBasis.mk horth hdense

private lemma hilbertBasisMap_apply {ι₁ ι₂ E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (e : ι₂ ≃ ι₁) (b : HilbertBasis ι₁ ℂ E₁) (i : ι₂) :
    hilbertBasisMap U e b i = U (b (e i)) := by
  rw [hilbertBasisMap]
  exact congrFun (HilbertBasis.coe_mk _ _) i

/-- Direct characterization of real spectral pairs via a `HilbertBasis Λ ℂ (Lp ℂ 2 ν)` whose
basis vectors agree almost everywhere with `x ↦ exp (-2πi l x)`. -/
theorem isSpectralPairReal_iff_exists_hilbertBasis (ν : Measure ℝ) [hν : IsProbabilityMeasure ν]
    (Λ : Set ℝ) :
    IsSpectralPairReal ν Λ ↔
      ∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 ν),
        ∀ l : Λ, (b l : ℝ → ℂ) =ᵐ[ν]
          fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (l.1 * x : ℂ)) := by
  let φ := Gabor.realEquivEuclideanFinOne
  let ν₁ : Measure (EuclideanSpace ℝ (Fin 1)) := ν.map φ
  have hφ_meas : Measurable φ := φ.continuous.measurable
  have hφ_symm_meas : Measurable φ.symm := φ.symm.continuous.measurable
  have : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr hν
  have hmp_fwd : MeasurePreserving φ ν ν₁ := ⟨hφ_meas, rfl⟩
  have hmp_bwd : MeasurePreserving φ.symm ν₁ ν :=
    ⟨hφ_symm_meas, by rw [Measure.map_map hφ_symm_meas hφ_meas]; simp [φ]⟩
  have hcomp_id : φ.symm ∘ φ =ᵐ[ν] id := ae_of_all ν fun x ↦ φ.symm_apply_apply x
  let U : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν₁ :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hmp_bwd hmp_fwd hcomp_id
  let e : Λ ≃ ↥(φ '' Λ) := Equiv.Set.image φ Λ φ.injective
  rw [isSpectralPairReal_iff, isSpectralPair_iff_exists_hilbertBasis ν₁ (φ '' Λ)]
  refine ⟨fun ⟨b₁, hb₁⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · refine ⟨hilbertBasisMap U.symm e b₁, fun l ↦ ?_⟩
    have h1 : (⇑(hilbertBasisMap U.symm e b₁ l) : ℝ → ℂ) =ᵐ[ν] ⇑(b₁ (e l)) ∘ φ := by
      rw [hilbertBasisMap_apply]
      exact Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ hmp_bwd hmp_fwd hcomp_id (b₁ (e l))
    have h2 : (⇑(b₁ (e l)) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[ν₁] expChar (φ l.1) := by
      rw [hb₁ (e l)]
      exact expCharLp_ae_eq ν₁ (φ l.1)
    have h3 : (⇑(b₁ (e l)) ∘ φ : ℝ → ℂ) =ᵐ[ν] expChar (φ l.1) ∘ φ :=
      hmp_fwd.quasiMeasurePreserving.ae_eq_comp h2
    filter_upwards [h1, h3] with x hx1 hx3
    rw [hx1, hx3]
    exact expChar_realEquivEuclideanFinOne l.1 x
  · refine ⟨hilbertBasisMap U e.symm b, fun l₁ ↦ ?_⟩
    rw [hilbertBasisMap_apply]
    apply Lp.ext
    have h1 : (⇑(U (b (e.symm l₁))) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[ν₁]
        ⇑(b (e.symm l₁)) ∘ φ.symm :=
      Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp_bwd hmp_fwd hcomp_id (b (e.symm l₁))
    have h2 : (⇑(b (e.symm l₁)) ∘ φ.symm : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[ν₁]
        fun v ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((e.symm l₁).1 * φ.symm v : ℂ)) :=
      hmp_bwd.quasiMeasurePreserving.ae_eq_comp (hb (e.symm l₁))
    have h3 : (⇑(expCharLp ν₁ l₁.1) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[ν₁] expChar l₁.1 :=
      expCharLp_ae_eq ν₁ l₁.1
    filter_upwards [h1, h2, h3] with v hv1 hv2 hv3
    rw [hv1, hv2, hv3]
    have hl₁ : φ (e.symm l₁).1 = l₁.1 := congrArg Subtype.val (e.apply_symm_apply l₁)
    rw [← hl₁]
    conv_rhs => rw [← φ.apply_symm_apply v]
    exact (expChar_realEquivEuclideanFinOne (e.symm l₁).1 (φ.symm v)).symm

end SpectralPairReal

/-! ### 3. Almost-everywhere injective projections and Theorem 1.2 -/

section ProjectionsTheorem

private lemma exists_ae_inv_projLine (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure ρ]
    (u : EuclideanSpace ℝ (Fin 2))
    (h_inj : ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet S ∧ ρ Sᶜ = 0 ∧ Set.InjOn (projLine u) S) :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin 2),
      Measurable g ∧
        (projLine u) ∘ g =ᵐ[projMeasure u ρ] id ∧
        g ∘ (projLine u) =ᵐ[ρ] id := by
  classical
  obtain ⟨S, hS_meas, hS_null, hS_inj⟩ := h_inj
  have hK_seq : ∀ n : ℕ, ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      K ⊆ S ∧ IsCompact K ∧ ρ (S \ K) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    have hε : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1))
    exact hS_meas.exists_isCompact_sdiff_lt (measure_ne_top ρ S) hε
  choose K hK_sub hK_comp hK_lt using hK_seq
  let C : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ ⋃ k ∈ Finset.range (n + 1), K k
  have hC_sub : ∀ n, C n ⊆ S := fun n ↦ Set.iUnion₂_subset fun k _ ↦ hK_sub k
  have hC_comp : ∀ n, IsCompact (C n) := fun n ↦
    (Finset.range (n + 1)).finite_toSet.isCompact_biUnion fun k _ ↦ hK_comp k
  have hC_sdiff_lt : ∀ n, ρ (S \ C n) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    have hsub : S \ C n ⊆ S \ K n := Set.sdiff_subset_sdiff_right
      (Set.subset_biUnion_of_mem (u := K) (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    exact (measure_mono hsub).trans_lt (hK_lt n)
  let Kinf : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ n, C n
  have hKinf_sub : Kinf ⊆ S := Set.iUnion_subset hC_sub
  have hKinf_inj : Set.InjOn (projLine u) Kinf := hS_inj.mono hKinf_sub
  have hS_sdiff_Kinf : ρ (S \ Kinf) = 0 := by
    by_contra hne
    have hfin : ρ (S \ Kinf) ≠ ⊤ := measure_ne_top ρ _
    have hpos : 0 < (ρ (S \ Kinf)).toReal := ENNReal.toReal_pos hne hfin
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hle : ρ (S \ Kinf) ≤ ρ (S \ C n) :=
      measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion C n))
    have hlt : ρ (S \ Kinf) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := hle.trans_lt (hC_sdiff_lt n)
    have hne_top : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ := by simp [ENNReal.inv_eq_top]
    have hr := (ENNReal.toReal_lt_toReal hfin hne_top).mpr hlt
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one, ← one_div] at hr
    linarith
  have hKinf_null : ρ Kinfᶜ = 0 := by
    have hsub : Kinfᶜ ⊆ Sᶜ ∪ (S \ Kinf) := fun x hx ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hx⟩
      · exact Or.inl hxS
    exact measure_mono_null hsub (measure_union_null hS_null hS_sdiff_Kinf)
  let p := projLine u
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦
    if hy : y ∈ p '' Kinf then Classical.choose hy else 0
  have hg_mem : ∀ {y : ℝ} (hy : y ∈ p '' Kinf), g y ∈ Kinf := fun {y} hy ↦ by
    simpa only [g, hy, ↓reduceDIte] using (Classical.choose_spec hy).1
  have hg_right : ∀ {y : ℝ} (hy : y ∈ p '' Kinf), p (g y) = y := fun {y} hy ↦ by
    simpa only [g, hy, ↓reduceDIte] using (Classical.choose_spec hy).2
  have hg_left : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ Kinf → g (p x) = x := fun {x} hx ↦ by
    have hy : p x ∈ p '' Kinf := ⟨x, hx, rfl⟩
    exact hKinf_inj (hg_mem hy) hx (hg_right hy)
  have hpKinf_meas : MeasurableSet (p '' Kinf) := by
    rw [show p '' Kinf = ⋃ n, p '' C n from Set.image_iUnion]
    refine MeasurableSet.iUnion fun n ↦ ?_
    exact ((hC_comp n).image (continuous_projLine u)).isClosed.measurableSet
  have hg_meas : Measurable g := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have himg : MeasurableSet (p '' (U ∩ Kinf)) := by
      have heq1 : p '' (U ∩ Kinf) = ⋃ n, p '' (U ∩ C n) := by
        rw [Set.inter_iUnion, Set.image_iUnion]
      rw [heq1]
      refine MeasurableSet.iUnion fun n ↦ ?_
      have hdiff : p '' (U ∩ C n) = (p '' C n) \ (p '' (C n \ U)) := by
        ext y
        constructor
        · rintro ⟨x, ⟨hxU, hxC⟩, rfl⟩
          refine ⟨⟨x, hxC, rfl⟩, ?_⟩
          rintro ⟨x', ⟨hx'C, hx'U⟩, hpx⟩
          have hxK : x ∈ Kinf := Set.mem_iUnion.mpr ⟨n, hxC⟩
          have hx'K : x' ∈ Kinf := Set.mem_iUnion.mpr ⟨n, hx'C⟩
          exact hx'U (hKinf_inj hx'K hxK hpx ▸ hxU)
        · rintro ⟨⟨x, hxC, rfl⟩, hnot⟩
          by_cases hxU : x ∈ U
          · exact ⟨x, ⟨hxU, hxC⟩, rfl⟩
          · exact False.elim (hnot ⟨x, ⟨hxC, hxU⟩, rfl⟩)
      rw [hdiff]
      have hm1 : MeasurableSet (p '' C n) :=
        ((hC_comp n).image (continuous_projLine u)).isClosed.measurableSet
      have hm2 : MeasurableSet (p '' (C n \ U)) :=
        (((hC_comp n).diff hU).image (continuous_projLine u)).isClosed.measurableSet
      exact hm1.diff hm2
    have hpre : g ⁻¹' U = if 0 ∈ U then p '' (U ∩ Kinf) ∪ (p '' Kinf)ᶜ else p '' (U ∩ Kinf) := by
      ext y
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U
      · simp only [h0, ↓reduceIte, Set.mem_preimage, Set.mem_union, Set.mem_compl_iff,
          Set.mem_image]
        by_cases hy : y ∈ p '' Kinf
        · constructor
          · intro hgy
            exact Or.inl ⟨g y, ⟨hgy, hg_mem hy⟩, hg_right hy⟩
          · rintro (⟨x, ⟨hxU, hxK⟩, rfl⟩ | hnot)
            · rwa [hg_left hxK]
            · exact False.elim (hnot hy)
        · constructor
          · intro _; exact Or.inr hy
          · intro _; simp only [g, hy, ↓reduceDIte, h0]
      · simp only [h0, ↓reduceIte, Set.mem_preimage, Set.mem_image]
        by_cases hy : y ∈ p '' Kinf
        · constructor
          · intro hgy; exact ⟨g y, ⟨hgy, hg_mem hy⟩, hg_right hy⟩
          · rintro ⟨x, ⟨hxU, hxK⟩, rfl⟩; rwa [hg_left hxK]
        · constructor
          · intro hgy; simp only [g, hy, ↓reduceDIte] at hgy; exact False.elim (h0 hgy)
          · rintro ⟨x, ⟨_, hxK⟩, rfl⟩; exact False.elim (hy ⟨x, hxK, rfl⟩)
    rw [hpre]
    split_ifs
    · exact himg.union hpKinf_meas.compl
    · exact himg
  have hgp_ae : g ∘ p =ᵐ[ρ] id := by
    change ∀ᵐ x ∂ρ, g (p x) = x
    rw [ae_iff]
    exact measure_mono_null (t := Kinfᶜ) (fun x hx hmem ↦ hx (hg_left hmem)) hKinf_null
  have hpg_ae : p ∘ g =ᵐ[projMeasure u ρ] id := by
    change ∀ᵐ y ∂projMeasure u ρ, p (g y) = y
    rw [ae_iff]
    have hsub : {y : ℝ | p (g y) ≠ y} ⊆ (p '' Kinf)ᶜ := fun y hy hmem ↦ hy (hg_right hmem)
    have hnull : projMeasure u ρ (p '' Kinf)ᶜ = 0 := by
      rw [projMeasure_apply u ρ hpKinf_meas.compl]
      exact measure_mono_null (t := Kinfᶜ) (fun x hx hxK ↦ hx (Set.mem_image_of_mem p hxK))
        hKinf_null
    exact measure_mono_null hsub hnull
  exact ⟨g, hg_meas, hpg_ae, hgp_ae⟩

/-- General projection equivalence for line spectra: if `‖u‖ = 1` and the orthogonal projection
`projLine u` is `ρ`-almost everywhere injective, then `(fun t ↦ t • u) '' Λ` is a spectrum of `ρ`
if and only if `Λ` is a spectrum of the projected measure `projMeasure u ρ`. -/
theorem isSpectralPair_image_smul_iff_isSpectralPairReal_of_ae_inj
    {ρ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure ρ]
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (h_inj : ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet S ∧ ρ Sᶜ = 0 ∧ Set.InjOn (projLine u) S)
    (Λ : Set ℝ) :
    IsSpectralPair ρ ((fun t : ℝ ↦ t • u) '' Λ) ↔ IsSpectralPairReal (projMeasure u ρ) Λ := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hinj_smul : Function.Injective (fun t : ℝ ↦ t • u) := smul_left_injective ℝ hu_ne
  let ν : Measure ℝ := projMeasure u ρ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_projMeasure u ρ
  constructor
  · intro h
    rw [isSpectralPair_iff_spectralSum_eq_one] at h
    rw [isSpectralPairReal_iff_spectralSumReal_eq_one]
    intro η
    have hQ := h (η • u)
    rw [spectralSum_def] at hQ
    let e : Λ ≃ ↥((fun t : ℝ ↦ t • u) '' Λ) := Equiv.Set.image (fun t : ℝ ↦ t • u) Λ hinj_smul
    rw [← e.tsum_eq] at hQ
    rw [spectralSumReal_def, ← hQ]
    refine tsum_congr fun l ↦ ?_
    have harg : η • u + (e l).1 = (η + l.1) • u := by
      change η • u + l.1 • u = (η + l.1) • u
      exact (add_smul η l.1 u).symm
    rw [harg, ← fourierMeasureReal_projMeasure u ρ (η + l.1)]
  · intro h
    obtain ⟨b, hb⟩ := (isSpectralPairReal_iff_exists_hilbertBasis ν Λ).mp h
    obtain ⟨g, hg_meas, hpg_ae, hgp_ae⟩ := exists_ae_inv_projLine ρ u h_inj
    have hp_mp : MeasurePreserving (projLine u) ρ ν := ⟨measurable_projLine u, rfl⟩
    have hg_mp : MeasurePreserving g ν ρ :=
      ⟨hg_meas, by
        change (projMeasure u ρ).map g = ρ
        rw [projMeasure_def, Measure.map_map hg_meas (measurable_projLine u),
          Measure.map_congr hgp_ae, Measure.map_id]⟩
    let U : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ρ := Lp.compMeasurePreservingₗᵢEquiv ℂ hp_mp hg_mp hpg_ae
    let e : Λ ≃ ↥((fun t : ℝ ↦ t • u) '' Λ) := Equiv.Set.image (fun t : ℝ ↦ t • u) Λ hinj_smul
    rw [isSpectralPair_iff_exists_hilbertBasis]
    refine ⟨hilbertBasisMap U e.symm b, fun l' ↦ ?_⟩
    rw [hilbertBasisMap_apply]
    apply Lp.ext
    have h1 : (⇑(U (b (e.symm l'))) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[ρ]
        ⇑(b (e.symm l')) ∘ projLine u :=
      Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hp_mp hg_mp hpg_ae (b (e.symm l'))
    have h2 : (⇑(b (e.symm l')) ∘ projLine u : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[ρ]
        fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((e.symm l').1 * projLine u x : ℂ)) :=
      hp_mp.quasiMeasurePreserving.ae_eq_comp (hb (e.symm l'))
    have h3 : (⇑(expCharLp ρ l'.1) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[ρ] expChar l'.1 :=
      expCharLp_ae_eq ρ l'.1
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    have hl' : (e.symm l').1 • u = l'.1 := congrArg Subtype.val (e.apply_symm_apply l')
    rw [← hl', expChar_def, real_inner_smul_left, ← projLine_def]
    push_cast; rfl

/-- For a Borel probability measure `ρ` on `ℝ²` supported on a finite union of line segments and a
unit vector `u` whose orthogonal projection is `ρ`-almost everywhere injective,
`(fun t ↦ t • u) '' Λ` is a spectrum of `ρ` if and only if `Λ` is a spectrum of the projected
measure `projMeasure u ρ`. -/
theorem isSpectralPair_image_smul_iff_isSpectralPairReal
    {ρ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure ρ]
    (hsupp : ∃ s : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      ρ.support = ⋃ p ∈ s, segment ℝ p.1 p.2)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (h_inj : ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet S ∧ ρ Sᶜ = 0 ∧ Set.InjOn (projLine u) S)
    (Λ : Set ℝ) :
    IsSpectralPair ρ ((fun t : ℝ ↦ t • u) '' Λ) ↔ IsSpectralPairReal (projMeasure u ρ) Λ := by
  rcases hsupp with ⟨s, hs⟩
  rcases h_inj with ⟨S, hS_meas, hS_null, hS_inj⟩
  have hseg_comp : IsCompact (⋃ p ∈ s, segment ℝ p.1 p.2) :=
    s.finite_toSet.isCompact_biUnion fun p _ ↦ by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
  have hseg_meas : MeasurableSet (⋃ p ∈ s, segment ℝ p.1 p.2) :=
    hseg_comp.isClosed.measurableSet
  have hseg_null : ρ (⋃ p ∈ s, segment ℝ p.1 p.2)ᶜ = 0 := by
    rw [← hs]
    exact Measure.measure_compl_support
  refine isSpectralPair_image_smul_iff_isSpectralPairReal_of_ae_inj hu
    ⟨S ∩ ⋃ p ∈ s, segment ℝ p.1 p.2, hS_meas.inter hseg_meas, ?_,
      hS_inj.mono Set.inter_subset_left⟩ Λ
  rw [Set.compl_inter]
  exact measure_union_null hS_null hseg_null

end ProjectionsTheorem

end Papers.arxiv_2501_11367
