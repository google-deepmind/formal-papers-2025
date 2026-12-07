module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Extension of a problem of Euler in Lorentz-Minkowski plane", arXiv:2508.17314
   (arXiv:2508.17314v1), https://arxiv.org/abs/2508.17314,
   DOI: https://doi.org/10.1016/j.exmath.2026.125811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2508_17314.MovingFrame

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximizing the Lorentzian $\alpha$-Energy in a Single Positive Cone Component

Collinear segment geometry, $O(1, 1)$ and positive dilation symmetry of the Lorentzian
$\alpha$-energy $E_\alpha$, null-coordinate AM--GM comparison engine, and complete proof of
same-component energy maximization (`arXiv:2508.17314v1`, Section 5, Theorem 5.1) under standard
Lean axioms. Origin-crossing collinear pairs ($0 \in S_{12}$, Theorem 5.2) are formalized in the
companion module `Papers.arxiv_2508_17314.OriginCrossingEnergy`.

## Main declarations

- `Papers.arxiv_2508_17314.segmentCurve`, `Papers.arxiv_2508_17314.nullPlus`,
  `Papers.arxiv_2508_17314.nullMinus`,
  `Papers.arxiv_2508_17314.zero_notMem_segment_iff_exists_pos_smul`,
  `Papers.arxiv_2508_17314.zero_mem_segment_iff_exists_neg_smul`
- `Papers.arxiv_2508_17314.lorentzAlphaEnergyDensity_le_null_amgm`,
  `Papers.arxiv_2508_17314.lorentzAlphaEnergy_segmentCurve_pos_pos`,
  `Papers.arxiv_2508_17314.lorentzAlphaEnergy_segmentCurve_unit_right`,
  `Papers.arxiv_2508_17314.lorentzAlphaEnergy_le_segmentCurve_of_zero_notMem`,
  `Papers.arxiv_2508_17314.exists_sameCone_maximizer_witness`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`),
  Section 5 (Theorem 5.1, lines 586--610).

## Formalization Notes

In the proof of Theorem 5.1 (line 603 of `arXiv:2508.17314v1`), the displayed antiderivative
$\int_1^r s^\alpha\,ds$ omits the denominator $\alpha + 1$ in the $\alpha \ne -1$ branch, writing
$r^{\alpha + 1} - 1$ in place of $(r^{\alpha + 1} - 1) / (\alpha + 1)$; Theorem 5.1 itself is
unaffected, and `lorentzAlphaEnergy_segmentCurve_unit_right` records the exact formula.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Topology

/-! ### 1. Collinear Segment Parametrization & Cone Geometry -/

/-- Canonical affine parametrization $t \mapsto (1 - t) P_1 + t P_2$ of the segment $S_{12}$. -/
def segmentCurve (P₁ P₂ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (1 - t) • P₁ + t • P₂
theorem segmentCurve_def (P₁ P₂ : ℝ × ℝ) :
    segmentCurve P₁ P₂ = fun t : ℝ ↦ (1 - t) • P₁ + t • P₂ := by rfl
@[simp, grind =] theorem segmentCurve_apply (P₁ P₂ : ℝ × ℝ) (t : ℝ) :
    segmentCurve P₁ P₂ t = (1 - t) • P₁ + t • P₂ := by rfl
theorem segmentCurve_zero (P₁ P₂ : ℝ × ℝ) : segmentCurve P₁ P₂ 0 = P₁ := by simp
theorem segmentCurve_one (P₁ P₂ : ℝ × ℝ) : segmentCurve P₁ P₂ 1 = P₂ := by simp
theorem image_segmentCurve_Icc (P₁ P₂ : ℝ × ℝ) :
    segmentCurve P₁ P₂ '' Icc (0 : ℝ) 1 = segment ℝ P₁ P₂ := (segment_eq_image ℝ P₁ P₂).symm

theorem hasDerivAt_segmentCurve (P₁ P₂ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (segmentCurve P₁ P₂) (P₂ - P₁) t := by
  rw [segmentCurve_def]
  exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const P₁).add
    ((hasDerivAt_id t).smul_const P₂)).congr_deriv (by ext <;> simp <;> ring)
theorem derivWithin_segmentCurve {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (P₁ P₂ : ℝ × ℝ) :
    derivWithin (segmentCurve P₁ P₂) (Icc a b) t = P₂ - P₁ :=
  (hasDerivAt_segmentCurve P₁ P₂ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
theorem contDiff_segmentCurve (P₁ P₂ : ℝ × ℝ) {n : ℕ∞ω} : ContDiff ℝ n (segmentCurve P₁ P₂) := by
  rw [segmentCurve_def]
  exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)

/-- When $Q(P_2 - P_1) > 0$, `segmentCurve P₁ P₂` is a $C^1$ spacelike curve on $[0, 1]$. -/
theorem isSpacelikeC1On_segmentCurve {P₁ P₂ : ℝ × ℝ} (hq : 0 < lorentzPlaneQuad (P₂ - P₁)) :
    IsSpacelikeC1On 0 1 (segmentCurve P₁ P₂) :=
  isSpacelikeC1On_iff.mpr ⟨(contDiff_segmentCurve P₁ P₂).contDiffOn,
    fun _ ht ↦ (derivWithin_segmentCurve zero_lt_one ht P₁ P₂).symm ▸ hq⟩

/-- Every point of $\mathcal{C}^+$ is nonzero. -/
theorem ne_zero_of_mem_posLorentzCone {P : ℝ × ℝ} (hP : P ∈ posLorentzCone) : P ≠ 0 := by
  rintro rfl; exact lt_irrefl 0 (by simpa using mem_posLorentzCone_iff.mp hP)

/-- Collinearity of $\{0, P_1, P_2\}$ with $P_1, P_2 \in \mathcal{C}^+$ yields $P_2 = c \cdot P_1$
for some $c \ne 0$. -/
theorem exists_ne_zero_smul_of_collinear_posLorentzCone {P₁ P₂ : ℝ × ℝ}
    (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) : ∃ c : ℝ, c ≠ 0 ∧ P₂ = c • P₁ := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol; rcases hcol with ⟨p₀, v, hv⟩
  obtain ⟨r₀, hr₀⟩ := hv 0 (by simp); obtain ⟨r₁, hr₁⟩ := hv P₁ (by simp)
  obtain ⟨r₂, hr₂⟩ := hv P₂ (by simp); have hp₀ := eq_neg_of_add_eq_zero_right hr₀.symm
  have h1 : P₁ = (r₁ - r₀) • v := by
    change P₁ = r₁ • v + p₀ at hr₁; rw [hp₀] at hr₁; ext <;> simp [hr₁] <;> ring
  have h2 : P₂ = (r₂ - r₀) • v := by
    change P₂ = r₂ • v + p₀ at hr₂; rw [hp₀] at hr₂; ext <;> simp [hr₂] <;> ring
  have hr₁_ne : r₁ - r₀ ≠ 0 := fun h0 ↦
    ne_zero_of_mem_posLorentzCone hP₁ (by rw [h1, h0, zero_smul])
  have hr₂_ne : r₂ - r₀ ≠ 0 := fun h0 ↦
    ne_zero_of_mem_posLorentzCone hP₂ (by rw [h2, h0, zero_smul])
  exact ⟨(r₂ - r₀) / (r₁ - r₀), div_ne_zero hr₂_ne hr₁_ne,
    by rw [h1, smul_smul, div_mul_cancel₀ _ hr₁_ne, ← h2]⟩

/-- For $P_1, P_2 \in \mathcal{C}^+$ collinear with $0$, $0 \notin S_{12}$ iff $P_2 = c \cdot P_1$
with $c > 0$. -/
theorem zero_notMem_segment_iff_exists_pos_smul {P₁ P₂ : ℝ × ℝ}
    (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) :
    (0 : ℝ × ℝ) ∉ segment ℝ P₁ P₂ ↔ ∃ c : ℝ, 0 < c ∧ P₂ = c • P₁ := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨c, hc_ne, rfl⟩ := exists_ne_zero_smul_of_collinear_posLorentzCone hP₁ hP₂ hcol
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · exfalso; apply h0; rw [← image_segmentCurve_Icc]; have h1c : 0 < 1 - c := by linarith
      refine ⟨1 / (1 - c), ⟨by positivity, div_le_one_of_le₀ (by linarith) h1c.le⟩, ?_⟩
      rw [segmentCurve_apply, smul_smul, ← add_smul]
      rw [show 1 - 1 / (1 - c) + 1 / (1 - c) * c = 0 by field_simp [h1c.ne']; ring, zero_smul]
    · exact ⟨c, hc_pos, rfl⟩
  · rintro ⟨c, hc, rfl⟩ hmem; rw [← image_segmentCurve_Icc] at hmem
    rcases hmem with ⟨t, ⟨ht0, ht1⟩, ht_eq⟩
    rw [segmentCurve_apply, smul_smul, ← add_smul] at ht_eq
    have hcoef : 0 < 1 - t + t * c := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · linarith
      · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos ht0' hc)
    exact ne_zero_of_mem_posLorentzCone hP₁ ((smul_eq_zero.mp ht_eq).resolve_left hcoef.ne')

/-- For $P_1, P_2 \in \mathcal{C}^+$ collinear with $0$, $0 \in S_{12}$ iff $P_2 = (-c) \cdot P_1$
with $c > 0$. -/
theorem zero_mem_segment_iff_exists_neg_smul {P₁ P₂ : ℝ × ℝ}
    (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) :
    (0 : ℝ × ℝ) ∈ segment ℝ P₁ P₂ ↔ ∃ c : ℝ, 0 < c ∧ P₂ = (-c) • P₁ := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨c, hc_ne, hc_eq⟩ := exists_ne_zero_smul_of_collinear_posLorentzCone hP₁ hP₂ hcol
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · exact ⟨-c, neg_pos.mpr hc_neg, by simpa using hc_eq⟩
    · exact ((zero_notMem_segment_iff_exists_pos_smul hP₁ hP₂ hcol).mpr ⟨c, hc_pos, hc_eq⟩ h0).elim
  · rintro ⟨c, hc, rfl⟩; rw [← image_segmentCurve_Icc]; have h1c : 0 < 1 + c := by linarith
    refine ⟨1 / (1 + c), ⟨by positivity, div_le_one_of_le₀ (by linarith) h1c.le⟩, ?_⟩
    rw [segmentCurve_apply, smul_smul, ← add_smul]
    rw [show 1 - 1 / (1 + c) + 1 / (1 + c) * (-c) = 0 by field_simp [h1c.ne']; ring, zero_smul]

/-- Same-cone segment geometry: when $P_1, P_2 \in \mathcal{C}^+$ are distinct, collinear with $0$,
and $0 \notin S_{12}$, `segmentCurve P₁ P₂` is spacelike and maps $[0, 1]$ into $\mathcal{C}^+$. -/
theorem isSpacelikeC1On_and_mapsTo_segmentCurve_of_zero_notMem {P₁ P₂ : ℝ × ℝ}
    (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone) (hne : P₁ ≠ P₂)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) (h0 : (0 : ℝ × ℝ) ∉ segment ℝ P₁ P₂) :
    0 < lorentzPlaneQuad (P₂ - P₁) ∧ IsSpacelikeC1On 0 1 (segmentCurve P₁ P₂) ∧
      MapsTo (segmentCurve P₁ P₂) (Icc 0 1) posLorentzCone := by
  obtain ⟨c, hc, rfl⟩ := (zero_notMem_segment_iff_exists_pos_smul hP₁ hP₂ hcol).mp h0
  have hc1 : c ≠ 1 := fun h1 ↦ hne (by rw [h1, one_smul])
  have hq : 0 < lorentzPlaneQuad (c • P₁ - P₁) := by
    rw [show c • P₁ - P₁ = (c - 1) • P₁ by ext <;> simp <;> ring, lorentzPlaneQuad_smul]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hc1)) (mem_posLorentzCone_iff.mp hP₁)
  refine ⟨hq, isSpacelikeC1On_segmentCurve hq, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  rw [mem_posLorentzCone_iff, segmentCurve_apply, smul_smul, ← add_smul, lorentzPlaneQuad_smul]
  have hcoef : 0 < 1 - t + t * c := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · linarith
    · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos ht0' hc)
  exact mul_pos (sq_pos_of_pos hcoef) (mem_posLorentzCone_iff.mp hP₁)

/-- Opposite-cone segment geometry: when $P_1, P_2 \in \mathcal{C}^+$ are collinear with $0$ and
$0 \in S_{12}$, $P_1 \ne P_2$ and `segmentCurve P₁ P₂` is spacelike on $[0, 1]$. -/
theorem ne_and_isSpacelikeC1On_segmentCurve_of_zero_mem {P₁ P₂ : ℝ × ℝ}
    (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) (h0 : (0 : ℝ × ℝ) ∈ segment ℝ P₁ P₂) :
    P₁ ≠ P₂ ∧ 0 < lorentzPlaneQuad (P₂ - P₁) ∧ IsSpacelikeC1On 0 1 (segmentCurve P₁ P₂) := by
  obtain ⟨c, hc, rfl⟩ := (zero_mem_segment_iff_exists_neg_smul hP₁ hP₂ hcol).mp h0
  have hne : P₁ ≠ (-c) • P₁ := fun h ↦ by
    have h' : (c + 1) • P₁ = 0 := by
      rw [add_smul, one_smul, add_comm]
      exact add_eq_zero_iff_eq_neg.mpr (by simpa [neg_smul] using h)
    exact ne_zero_of_mem_posLorentzCone hP₁ ((smul_eq_zero.mp h').resolve_left (by linarith))
  have hq : 0 < lorentzPlaneQuad ((-c) • P₁ - P₁) := by
    rw [show (-c) • P₁ - P₁ = (-(c + 1)) • P₁ by ext <;> simp <;> ring, lorentzPlaneQuad_smul]
    exact mul_pos (sq_pos_of_ne_zero (by linarith)) (mem_posLorentzCone_iff.mp hP₁)
  exact ⟨hne, hq, isSpacelikeC1On_segmentCurve hq⟩

private theorem exists_lorentzBoost_of_pos {P : ℝ × ℝ} (hP : P ∈ posLorentzCone) (hP1 : 0 < P.1) :
    ∃ θ : ℝ, lorentzBoost θ P = (Real.sqrt (lorentzPlaneQuad P), 0) := by
  have hq : 0 < lorentzPlaneQuad P := mem_posLorentzCone_iff.mp hP
  have habs : |P.2| < P.1 := by
    have h := mem_posLorentzCone_iff_abs_lt.mp hP; rwa [abs_of_pos hP1] at h
  set ρ := Real.sqrt (lorentzPlaneQuad P)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hq
  have hρ_sq : ρ ^ 2 = P.1 ^ 2 - P.2 ^ 2 := by rw [Real.sq_sqrt hq.le, lorentzPlaneQuad_apply]
  let θ := Real.log ((P.1 - P.2) / ρ)
  have hexp_θ : Real.exp θ = (P.1 - P.2) / ρ :=
    Real.exp_log (div_pos (by linarith [le_abs_self P.2]) hρ_pos)
  have hexp_neg : Real.exp (-θ) = (P.1 + P.2) / ρ := by
    rw [Real.exp_neg, hexp_θ]
    exact inv_eq_of_mul_eq_one_right (by field_simp [hρ_pos.ne']; linarith [hρ_sq])
  have hcosh : Real.cosh θ = P.1 / ρ := by rw [Real.cosh_eq, hexp_θ, hexp_neg]; ring
  have hsinh : Real.sinh θ = -P.2 / ρ := by rw [Real.sinh_eq, hexp_θ, hexp_neg]; ring
  refine ⟨θ, Prod.ext ?_ ?_⟩
  · rw [lorentzBoost_apply, hcosh, hsinh]; field_simp [hρ_pos.ne']; linarith [hρ_sq]
  · rw [lorentzBoost_apply, hcosh, hsinh]; field_simp [hρ_pos.ne']; ring

/-- Every point $P \in \mathcal{C}^+$ can be mapped to $(\sqrt{Q(P)}, 0)$ by a linear Lorentzian
isometry $L \in O(1, 1)$. -/
theorem exists_isIsometry_apply_eq_sqrt_zero {P : ℝ × ℝ} (hP : P ∈ posLorentzCone) :
    ∃ L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ),
      TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧
        L P = (Real.sqrt (lorentzPlaneQuad P), 0) := by
  have habs := mem_posLorentzCone_iff_abs_lt.mp hP
  have hP1_ne : P.1 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at habs; linarith [abs_nonneg P.2]
  rcases lt_or_gt_of_ne hP1_ne with hP1_neg | hP1_pos
  · have hRP : reflectX P ∈ posLorentzCone := by
      rw [mem_posLorentzCone_iff, reflectX_apply, lorentzPlaneQuad_apply]
      simpa [lorentzPlaneQuad_apply] using mem_posLorentzCone_iff.mp hP
    obtain ⟨θ, hθ⟩ := exists_lorentzBoost_of_pos hRP (by simp [hP1_neg])
    refine ⟨reflectX.trans (lorentzBoost θ), ?_, by simpa using hθ⟩
    change TauCeti.BilinForm.IsIsometry lorentzPlaneBilin
      ((lorentzBoost θ).toLinearMap ∘ₗ reflectX.toLinearMap)
    exact isIsometry_lorentzPlaneBilin_comp (isIsometry_lorentzBoost θ) isIsometry_reflectX
  · obtain ⟨θ, hθ⟩ := exists_lorentzBoost_of_pos hP hP1_pos
    exact ⟨lorentzBoost θ, isIsometry_lorentzBoost θ, hθ⟩

/-! ### 2. $O(1, 1)$ Invariance, Positive Dilation Scaling & Right-Cone Segment Energies -/

private theorem derivWithin_linearMap_comp {a b : ℝ} (hab : a < b)
    (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (M ∘ γ) (Icc a b) t = M (derivWithin γ (Icc a b) t) :=
  (M.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (((hγ.differentiableOn (by simp)) t ht).hasDerivWithinAt)).derivWithin
    (uniqueDiffOn_Icc hab t ht)

/-- $O(1, 1)$ invariance of `IsSpacelikeC1On`. -/
theorem IsSpacelikeC1On.map_isIsometry {a b : ℝ} (hab : a < b) {γ : ℝ → ℝ × ℝ}
    (hγ : IsSpacelikeC1On a b γ) {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L) : IsSpacelikeC1On a b (L ∘ γ) := by
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, hpos⟩
  refine isSpacelikeC1On_iff.mpr ⟨L.toContinuousLinearMap.contDiff.comp_contDiffOn hc1,
    fun t ht ↦ ?_⟩
  rw [derivWithin_linearMap_comp hab L γ hc1 ht, lorentzPlaneQuad_eq_bilin_self, hL.apply,
    ← lorentzPlaneQuad_eq_bilin_self]; exact hpos t ht

/-- Pointwise $O(1, 1)$ invariance of `lorentzAlphaEnergyDensity`. -/
theorem lorentzAlphaEnergyDensity_map_isIsometry (α : ℝ) {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L) (p v : ℝ × ℝ) :
    lorentzAlphaEnergyDensity α (L p) (L v) = lorentzAlphaEnergyDensity α p v := by
  rw [lorentzAlphaEnergyDensity_apply, lorentzAlphaEnergyDensity_apply,
    lorentzPlaneQuad_eq_bilin_self (L p), hL.apply, ← lorentzPlaneQuad_eq_bilin_self p,
    lorentzPlaneQuad_eq_bilin_self (L v), hL.apply, ← lorentzPlaneQuad_eq_bilin_self v]

/-- $O(1, 1)$ invariance of `lorentzAlphaEnergy` along $C^1$ curves. -/
theorem lorentzAlphaEnergy_map_isIsometry (α : ℝ) {a b : ℝ} (hab : a < b)
    {γ : ℝ → ℝ × ℝ} (hc1 : ContDiffOn ℝ 1 γ (Icc a b)) {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L) :
    lorentzAlphaEnergy α a b (L ∘ γ) = lorentzAlphaEnergy α a b γ := by
  rw [lorentzAlphaEnergy_apply, lorentzAlphaEnergy_apply]
  refine integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hab.le] at ht
  rw [Function.comp_apply, derivWithin_linearMap_comp hab L γ hc1 ht,
    lorentzAlphaEnergyDensity_map_isIsometry α hL]

/-- $O(1, 1)$ invariance of `lorentzAlphaEnergyENNReal` along $C^1$ curves. -/
theorem lorentzAlphaEnergyENNReal_map_isIsometry (α : ℝ) {a b : ℝ} (hab : a < b)
    {γ : ℝ → ℝ × ℝ} (hc1 : ContDiffOn ℝ 1 γ (Icc a b)) {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L) :
    lorentzAlphaEnergyENNReal α a b (L ∘ γ) = lorentzAlphaEnergyENNReal α a b γ := by
  rw [lorentzAlphaEnergyENNReal_apply, lorentzAlphaEnergyENNReal_apply]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [Function.comp_apply, derivWithin_linearMap_comp hab L γ hc1 ht,
    lorentzAlphaEnergyDensity_map_isIsometry α hL]

/-- Positive dilation scaling of `lorentzAlphaEnergyDensity` by $r^{\alpha + 1}$ ($0 < r$). -/
theorem lorentzAlphaEnergyDensity_const_smul (α : ℝ) {r : ℝ} (hr : 0 < r) (p v : ℝ × ℝ) :
    lorentzAlphaEnergyDensity α (r • p) (r • v) =
      r ^ (α + 1) * lorentzAlphaEnergyDensity α p v := by
  have hmul : α / 2 * ((2 : ℕ) : ℝ) = α := by norm_num
  have hr2 : (r ^ 2) ^ (α / 2) = r ^ α := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, mul_comm, hmul]
  rw [lorentzAlphaEnergyDensity_apply, lorentzAlphaEnergyDensity_apply, lorentzPlaneQuad_smul,
    lorentzPlaneQuad_smul, abs_mul, abs_of_pos (sq_pos_of_pos hr),
    Real.mul_rpow (sq_nonneg r) (abs_nonneg _), hr2, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr.le, Real.rpow_add_one hr.ne']; ring

/-- Positive dilation scaling of `lorentzAlphaEnergy` along $C^1$ curves ($0 < r$). -/
theorem lorentzAlphaEnergy_const_smul (α : ℝ) {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {γ : ℝ → ℝ × ℝ} (hc1 : ContDiffOn ℝ 1 γ (Icc a b)) :
    lorentzAlphaEnergy α a b (fun t ↦ r • γ t) = r ^ (α + 1) * lorentzAlphaEnergy α a b γ := by
  let M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := r • LinearMap.id
  rw [show (fun t ↦ r • γ t) = M ∘ γ from rfl, lorentzAlphaEnergy_apply, lorentzAlphaEnergy_apply,
    integral_of_le hab.le, integral_of_le hab.le, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [Function.comp_apply, derivWithin_linearMap_comp hab M γ hc1 (Ioc_subset_Icc_self ht)]
  exact lorentzAlphaEnergyDensity_const_smul α hr _ _

/-- Bridge from `IntegrableOn` on `Icc a b` (`a ≤ b`) to `lorentzAlphaEnergyENNReal` and
`lorentzAlphaEnergy`. -/
theorem lorentzAlphaEnergyENNReal_eq_ofReal_and_lt_top {α a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → ℝ × ℝ} (hint : IntegrableOn
      (fun t ↦ lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t)) (Icc a b)) :
    lorentzAlphaEnergyENNReal α a b γ = ENNReal.ofReal (lorentzAlphaEnergy α a b γ) ∧
      lorentzAlphaEnergyENNReal α a b γ < ⊤ := by
  have heq : lorentzAlphaEnergyENNReal α a b γ = ENNReal.ofReal (lorentzAlphaEnergy α a b γ) := by
    rw [lorentzAlphaEnergyENNReal_apply, lorentzAlphaEnergy_apply, integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ lorentzAlphaEnergyDensity_nonneg α _ _)]
  exact ⟨heq, heq ▸ ENNReal.ofReal_lt_top⟩

private def posPowerPrim (α x : ℝ) : ℝ :=
  if α = -1 then Real.log x else (x ^ (α + 1) - 1) / (α + 1)

private theorem hasDerivAt_posPowerPrim (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (posPowerPrim α) (x ^ α) x := by
  change HasDerivAt (fun y ↦ if α = -1 then Real.log y else (y ^ (α + 1) - 1) / (α + 1)) (x ^ α) x
  split_ifs with hα
  · subst hα; exact (Real.hasDerivAt_log hx.ne').congr_deriv (Real.rpow_neg_one x).symm
  · have hα1 : α + 1 ≠ 0 := fun h0 ↦ hα (by linarith)
    exact (((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hx.ne')).sub_const 1).div_const
      (α + 1)).congr_deriv (by rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hα1])

private theorem continuousOn_posPowerPrim (α : ℝ) : ContinuousOn (posPowerPrim α) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_posPowerPrim α hx).continuousAt.continuousWithinAt

private theorem strictMonoOn_posPowerPrim (α : ℝ) : StrictMonoOn (posPowerPrim α) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_posPowerPrim α) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hasDerivAt_posPowerPrim α hx).deriv]
  exact Real.rpow_pos_of_pos hx α

private theorem abs_sub_posPowerPrim (α : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    |posPowerPrim α r₂ - posPowerPrim α r₁| =
      if α = -1 then |Real.log (r₂ / r₁)| else |r₂ ^ (α + 1) - r₁ ^ (α + 1)| / |α + 1| := by
  unfold posPowerPrim; split_ifs with hα
  · rw [Real.log_div hr₂.ne' hr₁.ne']
  · rw [← abs_div]; congr 2; ring

private theorem integral_pos_null_coord_signed {α a b σ : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < f s)
    (habs_d : ∀ s ∈ Icc a b, |derivWithin f (Icc a b) s| = σ * derivWithin f (Icc a b) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ s in a..t, |f s| ^ α * |derivWithin f (Icc a b) s| =
      σ * (posPowerPrim α (f t) - posPowerPrim α (f a)) := by
  have hcomp_c : ContinuousOn (fun s ↦ σ * posPowerPrim α (f s)) (Icc a t) :=
    continuousOn_const.mul ((continuousOn_posPowerPrim α).comp
      (hf.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)) fun s hs ↦ hpos s ⟨hs.1, hs.2.trans ht.2⟩)
  have hd : ∀ s ∈ Ioo a t, HasDerivAt (fun r ↦ σ * posPowerPrim α (f r))
      (|f s| ^ α * |derivWithin f (Icc a b) s|) s := fun s hs ↦ by
    have hs_ab : s ∈ Ioo a b := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs_ab
    have hdiff := ((hf.differentiableOn (by simp)) s hs_cc).differentiableAt
      (Icc_mem_nhds hs_ab.1 hs_ab.2)
    have hdf : HasDerivAt f (derivWithin f (Icc a b) s) s := by
      rw [hdiff.derivWithin (uniqueDiffOn_Icc hab s hs_cc)]; exact hdiff.hasDerivAt
    exact (((hasDerivAt_posPowerPrim α (hpos s hs_cc)).comp s hdf).const_mul σ).congr_deriv
      (by rw [abs_of_pos (hpos s hs_cc), habs_d s hs_cc]; ring)
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg ht.1 hcomp_c hd
    (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) α) (abs_nonneg _))]; ring

/-! ### 3. Null-Coordinate AM--GM Comparison Engine & Same-Cone Maximization -/

/-- Forward null coordinate $u(p) = p_1 + p_2$ on $\mathbb{L}^2$. -/
def nullPlus : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
theorem nullPlus_def : nullPlus = LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ := by rfl
@[simp, grind =] theorem nullPlus_apply (p : ℝ × ℝ) : nullPlus p = p.1 + p.2 := by rfl

/-- Backward null coordinate $v(p) = p_1 - p_2$ on $\mathbb{L}^2$. -/
def nullMinus : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
theorem nullMinus_def : nullMinus = LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ := by rfl
@[simp, grind =] theorem nullMinus_apply (p : ℝ × ℝ) : nullMinus p = p.1 - p.2 := by rfl

theorem lorentzPlaneQuad_eq_nullPlus_mul_nullMinus (p : ℝ × ℝ) :
    lorentzPlaneQuad p = nullPlus p * nullMinus p := by
  rw [lorentzPlaneQuad_apply, nullPlus_apply, nullMinus_apply]; ring

theorem derivWithin_null_coords {a b : ℝ} (hab : a < b) {γ : ℝ → ℝ × ℝ}
    (hc1 : ContDiffOn ℝ 1 γ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (nullPlus ∘ γ) (Icc a b) t = nullPlus (derivWithin γ (Icc a b) t) ∧
      derivWithin (nullMinus ∘ γ) (Icc a b) t = nullMinus (derivWithin γ (Icc a b) t) := by
  have hd := ((hc1.differentiableOn (by simp)) t ht).hasDerivWithinAt
  exact ⟨(nullPlus.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin
      (uniqueDiffOn_Icc hab t ht),
    (nullMinus.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin
      (uniqueDiffOn_Icc hab t ht)⟩

/-- Along any $C^1$ spacelike curve on $[a, b]$ ($a < b$), both null derivatives $u'$ and $v'$
share the same strict sign everywhere on $[a, b]$. -/
theorem null_deriv_same_strict_sign {a b : ℝ} (hab : a < b) {γ : ℝ → ℝ × ℝ}
    (hγ : IsSpacelikeC1On a b γ) :
    (∀ t ∈ Icc a b, 0 < derivWithin (nullPlus ∘ γ) (Icc a b) t ∧
      0 < derivWithin (nullMinus ∘ γ) (Icc a b) t) ∨
    (∀ t ∈ Icc a b, derivWithin (nullPlus ∘ γ) (Icc a b) t < 0 ∧
      derivWithin (nullMinus ∘ γ) (Icc a b) t < 0) := by
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, hpos⟩
  let u' := derivWithin (nullPlus ∘ γ) (Icc a b); let v' := derivWithin (nullMinus ∘ γ) (Icc a b)
  have hprod : ∀ t ∈ Icc a b, 0 < u' t * v' t := fun t ht ↦ by
    obtain ⟨hu', hv'⟩ := derivWithin_null_coords hab hc1 ht
    dsimp [u', v']; rw [hu', hv', ← lorentzPlaneQuad_eq_nullPlus_mul_nullMinus]; exact hpos t ht
  have hu'_cont : ContinuousOn u' (Icc a b) :=
    (nullPlus.toContinuousLinearMap.contDiff.comp_contDiffOn hc1).continuousOn_derivWithin
      (uniqueDiffOn_Icc hab) le_rfl
  have hno0 : ∀ t ∈ Icc a b, (0 : ℝ) ∉ uIcc (u' a) (u' t) := fun t ht h0 ↦ by
    have hsub : uIcc a t ⊆ Icc a b := uIcc_of_le ht.1 ▸ Icc_subset_Icc le_rfl ht.2
    obtain ⟨c, hc_sub, hc0⟩ := intermediate_value_uIcc (hu'_cont.mono hsub) h0
    exact lt_irrefl 0 (by simpa [hc0] using hprod c (hsub hc_sub))
  have hua_ne : u' a ≠ 0 := fun h0 ↦ hno0 a ⟨le_rfl, hab.le⟩ (by simp [h0])
  rcases lt_or_gt_of_ne hua_ne with hua_neg | hua_pos
  · refine Or.inr fun t ht ↦ ?_
    have hut : u' t < 0 := lt_of_not_ge fun hge ↦
      hno0 t ht (uIcc_of_le (hua_neg.le.trans hge) ▸ ⟨hua_neg.le, hge⟩)
    exact ⟨hut, neg_of_mul_pos_right (hprod t ht) hut.le⟩
  · refine Or.inl fun t ht ↦ ?_
    have hut : 0 < u' t := lt_of_not_ge fun hle ↦
      hno0 t ht (uIcc_of_ge (hle.trans hua_pos.le) ▸ ⟨hle, hua_pos.le⟩)
    exact ⟨hut, pos_of_mul_pos_right (hprod t ht) hut.le⟩

theorem strictMonoOn_of_derivWithin_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t) : StrictMonoOn f (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hd := ((hf.differentiableOn (by simp)) t ht_cc).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  rw [← hd.derivWithin (uniqueDiffOn_Icc hab t ht_cc)]; exact hpos t ht_cc

theorem strictAntiOn_of_derivWithin_neg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hneg : ∀ t ∈ Icc a b, derivWithin f (Icc a b) t < 0) : StrictAntiOn f (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) hf.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hd := ((hf.differentiableOn (by simp)) t ht_cc).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  rw [← hd.derivWithin (uniqueDiffOn_Icc hab t ht_cc)]; exact hneg t ht_cc

/-- Pointwise null-coordinate AM--GM bound on `lorentzAlphaEnergyDensity` whenever $u \ne 0$,
$v \ne 0$, and $Q(w) > 0$. -/
theorem lorentzAlphaEnergyDensity_le_null_amgm (α : ℝ) {p w : ℝ × ℝ}
    (hu : nullPlus p ≠ 0) (hv : nullMinus p ≠ 0) (hw : 0 < lorentzPlaneQuad w) :
    lorentzAlphaEnergyDensity α p w ≤
      (|nullPlus p| ^ α * |nullPlus w| + |nullMinus p| ^ α * |nullMinus w|) / 2 ∧
    (lorentzAlphaEnergyDensity α p w =
      (|nullPlus p| ^ α * |nullPlus w| + |nullMinus p| ^ α * |nullMinus w|) / 2 ↔
      |nullPlus p| ^ α * |nullPlus w| = |nullMinus p| ^ α * |nullMinus w|) := by
  set U := |nullPlus p|; set V := |nullMinus p|; set U' := |nullPlus w|; set V' := |nullMinus w|
  have hU : 0 < U := abs_pos.mpr hu; have hV : 0 < V := abs_pos.mpr hv
  have hprod_vel : 0 < nullPlus w * nullMinus w := by
    rwa [← lorentzPlaneQuad_eq_nullPlus_mul_nullMinus]
  have hrad_eq : lorentzPlaneQuad w = U' * V' := by
    rw [lorentzPlaneQuad_eq_nullPlus_mul_nullMinus, ← abs_mul, abs_of_pos hprod_vel]
  let A := U ^ (α / 2) * Real.sqrt U'; let B := V ^ (α / 2) * Real.sqrt V'
  have hlhs : lorentzAlphaEnergyDensity α p w = A * B := by
    dsimp [A, B]; rw [lorentzAlphaEnergyDensity_apply, lorentzPlaneQuad_eq_nullPlus_mul_nullMinus,
      abs_mul, Real.mul_rpow hU.le hV.le, hrad_eq, Real.sqrt_mul (abs_nonneg _)]; ring
  have hmul2 : α / 2 * ((2 : ℕ) : ℝ) = α := by norm_num
  have hA2 : A ^ 2 = U ^ α * U' := by
    dsimp [A]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← Real.rpow_natCast (U ^ (α / 2)) 2,
      ← Real.rpow_mul hU.le, hmul2]
  have hB2 : B ^ 2 = V ^ α * V' := by
    dsimp [B]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← Real.rpow_natCast (V ^ (α / 2)) 2,
      ← Real.rpow_mul hV.le, hmul2]
  have hdiff : (U ^ α * U' + V ^ α * V') / 2 - lorentzAlphaEnergyDensity α p w =
      (A - B) ^ 2 / 2 := by rw [hlhs, ← hA2, ← hB2]; ring
  have hA_nn : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hU.le _) (Real.sqrt_nonneg _)
  have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hV.le _) (Real.sqrt_nonneg _)
  refine ⟨by nlinarith [sq_nonneg (A - B), hdiff], ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hAB : A = B := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [hdiff, heq]))
    rw [← hA2, ← hB2, hAB]
  · have hAB : A = B := by nlinarith [hA2, hB2, heq, hA_nn, hB_nn]
    linarith [hdiff, show (A - B) ^ 2 = 0 by rw [hAB]; ring]

/-- Image of a $C^1$ spacelike curve lying on the horizontal axis $y = 0$ equals the segment
between its endpoints. -/
theorem image_eq_segment_of_snd_eq_zero {a b : ℝ} (hab : a < b) {γ : ℝ → ℝ × ℝ}
    (hγ : IsSpacelikeC1On a b γ) (hy : ∀ t ∈ Icc a b, (γ t).2 = 0) :
    γ '' Icc a b = segment ℝ (γ a) (γ b) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩; have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, _⟩
  have hu_eq_x : ∀ t ∈ Icc a b, (nullPlus ∘ γ) t = (γ t).1 := fun t ht ↦ by
    simp [Function.comp, hy t ht]
  have hc1_u : ContDiffOn ℝ 1 (nullPlus ∘ γ) (Icc a b) :=
    nullPlus.toContinuousLinearMap.contDiff.comp_contDiffOn hc1
  let e : ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.inl ℝ ℝ ℝ
  have hγ_eq : ∀ t ∈ Icc a b, γ t = e ((γ t).1) := fun t ht ↦ Prod.ext rfl (hy t ht)
  have hx_img : (fun t ↦ (γ t).1) '' Icc a b = uIcc (γ a).1 (γ b).1 := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      rcases null_deriv_same_strict_sign hab hγ with hpos | hneg
      · have hm := ((strictMonoOn_of_derivWithin_pos hab hc1_u fun s hs ↦ (hpos s hs).1).congr
          hu_eq_x).monotoneOn
        rw [uIcc_of_le (hm ha hb hab.le)]; exact ⟨hm ha ht ht.1, hm ht hb ht.2⟩
      · have hm := ((strictAntiOn_of_derivWithin_neg hab hc1_u fun s hs ↦ (hneg s hs).1).congr
          hu_eq_x).antitoneOn
        rw [uIcc_of_ge (hm ha hb hab.le)]; exact ⟨hm ht hb ht.2, hm ha ht ht.1⟩
    · intro hx
      have hcont : ContinuousOn (fun t ↦ (γ t).1) (uIcc a b) :=
        uIcc_of_le hab.le ▸ continuous_fst.comp_continuousOn hc1.continuousOn
      obtain ⟨t, ht, hxt⟩ := intermediate_value_uIcc hcont hx
      exact ⟨t, uIcc_of_le hab.le ▸ ht, hxt⟩
  have huIcc_seg : uIcc (γ a).1 (γ b).1 = segment ℝ (γ a).1 (γ b).1 := by
    rcases le_total (γ a).1 (γ b).1 with hle | hge
    · rw [uIcc_of_le hle, segment_eq_Icc hle]
    · rw [uIcc_of_ge hge, segment_symm, segment_eq_Icc hge]
  rw [image_congr hγ_eq, ← image_image, hx_img, huIcc_seg, segment_eq_image ℝ, image_image,
    segment_eq_image ℝ]
  exact image_congr fun θ _ ↦ by ext <;> simp [e, hy a ha, hy b hb]

theorem linearEquiv_comp_segmentCurve (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (P₁ P₂ : ℝ × ℝ) :
    (L ∘ segmentCurve P₁ P₂) = segmentCurve (L P₁) (L P₂) := by ext t <;> simp [segmentCurve_apply]

theorem image_eq_segment_iff_linearEquiv (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ))
    {s : Set ℝ} {γ : ℝ → ℝ × ℝ} {P₁ P₂ : ℝ × ℝ} :
    (L ∘ γ) '' s = segment ℝ (L P₁) (L P₂) ↔ γ '' s = segment ℝ P₁ P₂ := by
  rw [← image_segmentCurve_Icc, ← image_segmentCurve_Icc, ← linearEquiv_comp_segmentCurve,
    image_comp, image_comp, (L.injective.image_injective).eq_iff]

private theorem exists_sign_null_deriv {α r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hab : a < b) {γ : ℝ → ℝ × ℝ} (hγ : IsSpacelikeC1On a b γ)
    (hγa : γ a = (r₁, 0)) (hγb : γ b = (r₂, 0)) :
    ∃ σ : ℝ, σ ≠ 0 ∧ (∀ t ∈ Icc a b, 0 < (nullPlus ∘ γ) t ∧ 0 < (nullMinus ∘ γ) t) ∧
      (∀ s ∈ Icc a b,
        |derivWithin (nullPlus ∘ γ) (Icc a b) s| = σ * derivWithin (nullPlus ∘ γ) (Icc a b) s) ∧
      (∀ s ∈ Icc a b,
        |derivWithin (nullMinus ∘ γ) (Icc a b) s| = σ * derivWithin (nullMinus ∘ γ) (Icc a b) s) ∧
      σ * (posPowerPrim α r₂ - posPowerPrim α r₁) =
        |posPowerPrim α r₂ - posPowerPrim α r₁| := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩; have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, _⟩
  have hc1_u : ContDiffOn ℝ 1 (nullPlus ∘ γ) (Icc a b) :=
    nullPlus.toContinuousLinearMap.contDiff.comp_contDiffOn hc1
  have hc1_v : ContDiffOn ℝ 1 (nullMinus ∘ γ) (Icc a b) :=
    nullMinus.toContinuousLinearMap.contDiff.comp_contDiffOn hc1
  have hua : (nullPlus ∘ γ) a = r₁ := by simp [hγa]
  have hub : (nullPlus ∘ γ) b = r₂ := by simp [hγb]
  have hva : (nullMinus ∘ γ) a = r₁ := by simp [hγa]
  have hvb : (nullMinus ∘ γ) b = r₂ := by simp [hγb]
  rcases null_deriv_same_strict_sign hab hγ with hpos | hneg
  · have hmu := (strictMonoOn_of_derivWithin_pos hab hc1_u fun s hs ↦ (hpos s hs).1).monotoneOn
    have hmv := (strictMonoOn_of_derivWithin_pos hab hc1_v fun s hs ↦ (hpos s hs).2).monotoneOn
    have hle_r : r₁ ≤ r₂ := by rw [← hub, ← hua]; exact hmu ha hb hab.le
    exact ⟨1, one_ne_zero, fun t ht ↦ ⟨lt_of_lt_of_le (hua ▸ hr₁) (hmu ha ht ht.1),
        lt_of_lt_of_le (hva ▸ hr₁) (hmv ha ht ht.1)⟩,
      fun s hs ↦ by rw [abs_of_pos (hpos s hs).1, one_mul],
      fun s hs ↦ by rw [abs_of_pos (hpos s hs).2, one_mul],
      by rw [one_mul,
        abs_of_nonneg (sub_nonneg.mpr ((strictMonoOn_posPowerPrim α).monotoneOn hr₁ hr₂ hle_r))]⟩
  · have hmu := (strictAntiOn_of_derivWithin_neg hab hc1_u fun s hs ↦ (hneg s hs).1).antitoneOn
    have hmv := (strictAntiOn_of_derivWithin_neg hab hc1_v fun s hs ↦ (hneg s hs).2).antitoneOn
    have hge_r : r₂ ≤ r₁ := by rw [← hub, ← hua]; exact hmu ha hb hab.le
    exact ⟨-1, by norm_num, fun t ht ↦ ⟨lt_of_lt_of_le (hub ▸ hr₂) (hmu ht hb ht.2),
        lt_of_lt_of_le (hvb ▸ hr₂) (hmv ht hb ht.2)⟩,
      fun s hs ↦ by rw [abs_of_neg (hneg s hs).1]; ring,
      fun s hs ↦ by rw [abs_of_neg (hneg s hs).2]; ring,
      by rw [abs_sub_comm, abs_of_nonneg
          (sub_nonneg.mpr ((strictMonoOn_posPowerPrim α).monotoneOn hr₂ hr₁ hge_r))]; ring⟩

private theorem continuousOn_abs_rpow_mul_deriv {α a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t) :
    ContinuousOn (fun t ↦ |f t| ^ α * |derivWithin f (Icc a b) t|) (Icc a b) :=
  ((continuous_abs.comp_continuousOn hf.continuousOn).rpow_const fun t ht ↦
    Or.inl (abs_ne_zero.mpr (hpos t ht).ne')).mul
    (continuous_abs.comp_continuousOn (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))

private theorem max_energy_right_axis_raw (α : ℝ) {r₁ r₂ a b : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hab : a < b) {γ : ℝ → ℝ × ℝ}
    (hγ : IsSpacelikeC1On a b γ) (hγa : γ a = (r₁, 0)) (hγb : γ b = (r₂, 0)) :
    MapsTo γ (Icc a b) rightPosCone ∧
      IntegrableOn (fun t ↦ lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t))
        (Icc a b) ∧
      lorentzAlphaEnergy α a b γ ≤ |posPowerPrim α r₂ - posPowerPrim α r₁| ∧
      (lorentzAlphaEnergy α a b γ = |posPowerPrim α r₂ - posPowerPrim α r₁| ↔
        γ '' Icc a b = segment ℝ (r₁, 0) (r₂, 0)) := by
  obtain ⟨σ, hσ_ne, huv_pos, habs_u, habs_v, hprim_sub⟩ :=
    exists_sign_null_deriv hr₁ hr₂ hab hγ hγa hγb
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, hvel⟩
  let u := nullPlus ∘ γ; let v := nullMinus ∘ γ
  have hc1_u : ContDiffOn ℝ 1 u (Icc a b) :=
    nullPlus.toContinuousLinearMap.contDiff.comp_contDiffOn hc1
  have hc1_v : ContDiffOn ℝ 1 v (Icc a b) :=
    nullMinus.toContinuousLinearMap.contDiff.comp_contDiffOn hc1
  have hmaps : MapsTo γ (Icc a b) rightPosCone := fun t ht ↦ by
    obtain ⟨hut, hvt⟩ := huv_pos t ht; rw [mem_rightPosCone_iff, abs_lt]
    change 0 < (γ t).1 + (γ t).2 at hut; change 0 < (γ t).1 - (γ t).2 at hvt
    exact ⟨by linarith, by linarith⟩
  let u' := derivWithin u (Icc a b); let v' := derivWithin v (Icc a b)
  let F := fun t ↦ lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t)
  let G := fun t ↦ (|u t| ^ α * |u' t| + |v t| ^ α * |v' t|) / 2
  have hu_c := continuousOn_abs_rpow_mul_deriv (α := α) hab hc1_u fun t ht ↦ (huv_pos t ht).1
  have hv_c := continuousOn_abs_rpow_mul_deriv (α := α) hab hc1_v fun t ht ↦ (huv_pos t ht).2
  have hG_int : IntegrableOn G (Icc a b) :=
    ((hu_c.add hv_c).div_const 2).integrableOn_compact isCompact_Icc
  have hF_int : IntegrableOn F (Icc a b) := by
    have h1 : ContinuousOn (fun t ↦ |lorentzPlaneQuad (γ t)| ^ (α / 2)) (Icc a b) :=
      (continuous_abs.comp_continuousOn
        (continuous_lorentzPlaneQuad.comp_continuousOn hc1.continuousOn)).rpow_const fun t ht ↦
          Or.inl (abs_ne_zero.mpr (by
            dsimp; rw [lorentzPlaneQuad_eq_nullPlus_mul_nullMinus]
            exact mul_ne_zero (huv_pos t ht).1.ne' (huv_pos t ht).2.ne'))
    have h2 := Real.continuous_sqrt.comp_continuousOn (continuous_lorentzPlaneQuad.comp_continuousOn
      (hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))
    exact ((h1.mul h2).congr fun _ _ ↦ lorentzAlphaEnergyDensity_apply α _ _).integrableOn_compact
      isCompact_Icc
  have hFG_le : ∀ t ∈ Icc a b, F t ≤ G t ∧
      (F t = G t ↔ |u t| ^ α * |u' t| = |v t| ^ α * |v' t|) := fun t ht ↦ by
    obtain ⟨hu'_eq, hv'_eq⟩ := derivWithin_null_coords hab hc1 ht
    simpa [F, G, u, v, u', v', hu'_eq, hv'_eq] using
      lorentzAlphaEnergyDensity_le_null_amgm α (huv_pos t ht).1.ne' (huv_pos t ht).2.ne' (hvel t ht)
  have hint_G_eq : ∫ t in a..b, G t = |posPowerPrim α r₂ - posPowerPrim α r₁| := by
    dsimp [G]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mpr
          (hu_c.integrableOn_compact isCompact_Icc))
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mpr
          (hv_c.integrableOn_compact isCompact_Icc)),
      integral_pos_null_coord_signed hab hc1_u (fun s hs ↦ (huv_pos s hs).1) habs_u hb,
      integral_pos_null_coord_signed hab hc1_v (fun s hs ↦ (huv_pos s hs).2) habs_v hb,
      show u a = r₁ by simp [u, hγa], show u b = r₂ by simp [u, hγb],
      show v a = r₁ by simp [v, hγa], show v b = r₂ by simp [v, hγb], ← hprim_sub]; ring
  have hle_energy : lorentzAlphaEnergy α a b γ ≤ |posPowerPrim α r₂ - posPowerPrim α r₁| := by
    rw [lorentzAlphaEnergy_apply, ← hint_G_eq]
    exact integral_mono_on hab.le
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mpr hF_int)
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mpr hG_int)
      fun t ht ↦ (hFG_le t ht).1
  refine ⟨hmaps, hF_int, hle_energy, ⟨fun heq_E ↦ ?_, fun himg ↦ ?_⟩⟩
  · have hae_eq : F =ᵐ[volume.restrict (Icc a b)] G :=
      (MeasureTheory.integral_eq_iff_of_ae_le hF_int hG_int
        (ae_restrict_iff' measurableSet_Icc |>.mpr
          (Eventually.of_forall fun t ht ↦ (hFG_le t ht).1))).mp
        (by rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← integral_of_le hab.le,
          ← integral_of_le hab.le, ← lorentzAlphaEnergy_apply, heq_E, hint_G_eq])
    have hy0 : ∀ t ∈ Icc a b, (γ t).2 = 0 := fun t ht ↦ by
      have hae_t : F =ᵐ[volume.restrict (Ioc a t)] G :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
          le_rfl) hae_eq
      have h_eq : ∫ s in a..t, |u s| ^ α * |u' s| = ∫ s in a..t, |v s| ^ α * |v' s| := by
        rw [integral_of_le ht.1, integral_of_le ht.1]; refine integral_congr_ae ?_
        filter_upwards [hae_t, ae_restrict_mem measurableSet_Ioc] with s hFG_s hs_ioc
        exact (hFG_le s ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩).2.mp hFG_s
      rw [integral_pos_null_coord_signed hab hc1_u (fun s hs ↦ (huv_pos s hs).1) habs_u ht,
        integral_pos_null_coord_signed hab hc1_v (fun s hs ↦ (huv_pos s hs).2) habs_v ht,
        show u a = r₁ by simp [u, hγa], show v a = r₁ by simp [v, hγa],
        mul_right_inj' hσ_ne, sub_left_inj] at h_eq
      have huv_eq : u t = v t :=
        (strictMonoOn_posPowerPrim α).injOn (huv_pos t ht).1 (huv_pos t ht).2 h_eq
      change (γ t).1 + (γ t).2 = (γ t).1 - (γ t).2 at huv_eq; linarith
    rw [← hγa, ← hγb]; exact image_eq_segment_of_snd_eq_zero hab hγ hy0
  · have hy0 : ∀ t ∈ Icc a b, (γ t).2 = 0 := fun t ht ↦ by
      have hmem : γ t ∈ segment ℝ (r₁, 0) (r₂, 0) := himg ▸ ⟨t, ht, rfl⟩
      rw [← image_segmentCurve_Icc] at hmem
      rcases hmem with ⟨θ, _, hθ_eq⟩; rw [← hθ_eq, segmentCurve_apply]; simp
    have huv_eq : ∀ t ∈ Icc a b, u t = v t := fun t ht ↦ by
      dsimp [u, v, Function.comp]; simp [hy0 t ht]
    rw [lorentzAlphaEnergy_apply, ← hint_G_eq]
    refine integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hab.le] at ht
    exact (hFG_le t ht).2.mpr (by
      rw [huv_eq t ht, show u' t = v' t from derivWithin_congr huv_eq (huv_eq t ht)])

/-- Closed-form energy of the segment joining $(r_1, 0)$ and $(r_2, 0)$ in the right cone
($0 < r_1, 0 < r_2$). -/
theorem lorentzAlphaEnergy_segmentCurve_pos_pos (α : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    IntegrableOn (fun t ↦ lorentzAlphaEnergyDensity α (segmentCurve (r₁, 0) (r₂, 0) t)
        (derivWithin (segmentCurve (r₁, 0) (r₂, 0)) (Icc 0 1) t)) (Icc 0 1) ∧
      lorentzAlphaEnergy α 0 1 (segmentCurve (r₁, 0) (r₂, 0)) =
        if α = -1 then |Real.log (r₂ / r₁)|
        else |r₂ ^ (α + 1) - r₁ ^ (α + 1)| / |α + 1| := by
  rw [← abs_sub_posPowerPrim α hr₁ hr₂]
  rcases eq_or_ne r₁ r₂ with rfl | hne
  · have hzero : ∀ t ∈ Icc (0 : ℝ) 1,
        lorentzAlphaEnergyDensity α (segmentCurve (r₁, 0) (r₁, 0) t)
          (derivWithin (segmentCurve (r₁, 0) (r₁, 0)) (Icc 0 1) t) = 0 := fun t ht ↦ by
      rw [derivWithin_segmentCurve zero_lt_one ht, sub_self, lorentzAlphaEnergyDensity_apply]
      simp [lorentzPlaneQuad_apply]
    refine ⟨(integrableOn_zero (s := Icc 0 1)).congr_fun (fun t ht ↦ (hzero t ht).symm)
        measurableSet_Icc, ?_⟩
    rw [lorentzAlphaEnergy_apply,
      integral_congr fun t ht ↦ hzero t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)]; simp
  · have hsp : IsSpacelikeC1On 0 1 (segmentCurve (r₁, 0) (r₂, 0)) := by
      refine isSpacelikeC1On_segmentCurve ?_
      rw [lorentzPlaneQuad_apply]; simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    obtain ⟨_, hint, _, heq_iff⟩ := max_energy_right_axis_raw α hr₁ hr₂ zero_lt_one hsp
      (segmentCurve_zero _ _) (segmentCurve_one _ _)
    exact ⟨hint, heq_iff.mpr (image_segmentCurve_Icc _ _)⟩

/-- Closed-form energy formula on $[(1, 0), (r, 0)]$ for $1 \le r$:
$E_\alpha[S_{12}] = \log r$ for $\alpha = -1$, and $(r^{\alpha + 1} - 1) / (\alpha + 1)$ for
$\alpha \ne -1$. -/
theorem lorentzAlphaEnergy_segmentCurve_unit_right (α : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    lorentzAlphaEnergy α 0 1 (segmentCurve (1, 0) (r, 0)) =
      if α = -1 then Real.log r else (r ^ (α + 1) - 1) / (α + 1) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [(lorentzAlphaEnergy_segmentCurve_pos_pos α zero_lt_one hr_pos).2,
    ← abs_sub_posPowerPrim α zero_lt_one hr_pos]
  have h0 : posPowerPrim α 1 = 0 := by unfold posPowerPrim; split_ifs <;> simp
  rw [h0, sub_zero, abs_of_nonneg
    (h0 ▸ (strictMonoOn_posPowerPrim α).monotoneOn zero_lt_one hr_pos hr)]; rfl

/-- Energy maximization for collinear points in the same component of $\mathcal{C}^+$: for all
$\alpha \in \mathbb{R}$, if $P_1, P_2 \in \mathcal{C}^+$ are collinear with $0$ and
$0 \notin S_{12}$, then every $C^1$ spacelike curve $\gamma : [a, b] \to \mathbb{L}^2$ joining
$P_1$ to $P_2$ stays in $\mathcal{C}^+$, has finite $\alpha$-energy bounded above by the segment
$S_{12}$, and attains $E_\alpha[\gamma] = E_\alpha[S_{12}]$ if and only if
$\gamma([a, b]) = S_{12}$. -/
theorem lorentzAlphaEnergy_le_segmentCurve_of_zero_notMem (α : ℝ) {P₁ P₂ : ℝ × ℝ}
    (hP₁ : P₁ ∈ posLorentzCone) (hP₂ : P₂ ∈ posLorentzCone)
    (hcol : Collinear ℝ ({0, P₁, P₂} : Set (ℝ × ℝ))) (h0 : (0 : ℝ × ℝ) ∉ segment ℝ P₁ P₂)
    {a b : ℝ} (hab : a < b) {γ : ℝ → ℝ × ℝ} (hγ : IsSpacelikeC1On a b γ)
    (hγa : γ a = P₁) (hγb : γ b = P₂) :
    MapsTo γ (Icc a b) posLorentzCone ∧ lorentzAlphaEnergyENNReal α a b γ < ⊤ ∧
      lorentzAlphaEnergy α a b γ ≤ lorentzAlphaEnergy α 0 1 (segmentCurve P₁ P₂) ∧
      lorentzAlphaEnergyENNReal α a b γ ≤
        lorentzAlphaEnergyENNReal α 0 1 (segmentCurve P₁ P₂) ∧
      (lorentzAlphaEnergy α a b γ = lorentzAlphaEnergy α 0 1 (segmentCurve P₁ P₂) ↔
        γ '' Icc a b = segment ℝ P₁ P₂) := by
  obtain ⟨c, hc, hP₂_eq⟩ := (zero_notMem_segment_iff_exists_pos_smul hP₁ hP₂ hcol).mp h0
  obtain ⟨L, hL_iso, hLP₁⟩ := exists_isIsometry_apply_eq_sqrt_zero hP₁
  set r₁ := Real.sqrt (lorentzPlaneQuad P₁)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (mem_posLorentzCone_iff.mp hP₁)
  have hr₂ : 0 < c * r₁ := mul_pos hc hr₁
  have hLP₂ : L P₂ = (c * r₁, 0) := by rw [hP₂_eq, map_smul, hLP₁]; ext <;> simp
  let M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := L.toLinearMap
  obtain ⟨hmaps_L, hint_L, hle_raw, heq_iff_raw⟩ := max_energy_right_axis_raw α hr₁ hr₂ hab
    (hγ.map_isIsometry hab hL_iso) (by simp [hγa, hLP₁]) (by simp [hγb, hLP₂])
  have hseg_val : lorentzAlphaEnergy α 0 1 (segmentCurve (r₁, 0) (c * r₁, 0)) =
      |posPowerPrim α (c * r₁) - posPowerPrim α r₁| := by
    rw [(lorentzAlphaEnergy_segmentCurve_pos_pos α hr₁ hr₂).2, abs_sub_posPowerPrim α hr₁ hr₂]
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, _⟩
  have hE_γ := lorentzAlphaEnergy_map_isIsometry α hab hc1 hL_iso
  have hENN_γ := lorentzAlphaEnergyENNReal_map_isIsometry α hab hc1 hL_iso
  have hseg_comp : (M ∘ segmentCurve P₁ P₂) = segmentCurve (r₁, 0) (c * r₁, 0) :=
    hLP₁ ▸ hLP₂ ▸ linearEquiv_comp_segmentCurve L P₁ P₂
  have hc1_seg := (contDiff_segmentCurve P₁ P₂).contDiffOn (s := Icc 0 1) (n := 1)
  have hE_seg : lorentzAlphaEnergy α 0 1 (segmentCurve (r₁, 0) (c * r₁, 0)) =
      lorentzAlphaEnergy α 0 1 (segmentCurve P₁ P₂) :=
    hseg_comp ▸ lorentzAlphaEnergy_map_isIsometry α zero_lt_one hc1_seg hL_iso
  have hENN_seg : lorentzAlphaEnergyENNReal α 0 1 (segmentCurve (r₁, 0) (c * r₁, 0)) =
      lorentzAlphaEnergyENNReal α 0 1 (segmentCurve P₁ P₂) :=
    hseg_comp ▸ lorentzAlphaEnergyENNReal_map_isIsometry α zero_lt_one hc1_seg hL_iso
  obtain ⟨hENN_L_eq, hENN_L_lt⟩ := lorentzAlphaEnergyENNReal_eq_ofReal_and_lt_top hab.le hint_L
  obtain ⟨hENN_seg_eq, _⟩ := lorentzAlphaEnergyENNReal_eq_ofReal_and_lt_top zero_le_one
    (lorentzAlphaEnergy_segmentCurve_pos_pos α hr₁ hr₂).1
  have hmaps : MapsTo γ (Icc a b) posLorentzCone := fun t ht ↦ by
    rw [mem_posLorentzCone_iff, lorentzPlaneQuad_eq_bilin_self, ← hL_iso.apply,
      ← lorentzPlaneQuad_eq_bilin_self]
    exact mem_posLorentzCone_iff.mp (posLorentzCone_eq_union ▸ Or.inl (hmaps_L ht))
  refine ⟨hmaps, hENN_γ ▸ hENN_L_lt, by rwa [← hE_γ, ← hE_seg, hseg_val], ?_, ?_⟩
  · rw [← hENN_γ, ← hENN_seg, hENN_L_eq, hENN_seg_eq, hseg_val]
    exact ENNReal.ofReal_le_ofReal hle_raw
  · rw [← hE_γ, ← hE_seg, hseg_val, heq_iff_raw, show (M ∘ γ) = (L ∘ γ) from rfl, ← hLP₁, ← hLP₂,
      image_eq_segment_iff_linearEquiv]

/-- Concrete intended-domain instantiation of same-cone energy maximization on $P_1 = (1, 0)$,
$P_2 = (2, 0)$: all hypotheses hold and the segment maximizer has energy $\log 2$ at
$\alpha = -1$. -/
theorem exists_sameCone_maximizer_witness :
    ((1, 0) : ℝ × ℝ) ∈ posLorentzCone ∧ ((2, 0) : ℝ × ℝ) ∈ posLorentzCone ∧
      Collinear ℝ ({0, ((1, 0) : ℝ × ℝ), (2, 0)} : Set (ℝ × ℝ)) ∧
      (0 : ℝ × ℝ) ∉ segment ℝ ((1, 0) : ℝ × ℝ) (2, 0) ∧
      IsSpacelikeC1On 0 1 (segmentCurve (1, 0) (2, 0)) ∧
      lorentzAlphaEnergy (-1) 0 1 (segmentCurve (1, 0) (2, 0)) = Real.log 2 ∧
      ∀ γ : ℝ → ℝ × ℝ, IsSpacelikeC1On 0 1 γ → γ 0 = (1, 0) → γ 1 = (2, 0) →
        lorentzAlphaEnergy (-1) 0 1 γ ≤ Real.log 2 := by
  have hP₁ : ((1, 0) : ℝ × ℝ) ∈ posLorentzCone := by simp [mem_posLorentzCone_iff]
  have hP₂ : ((2, 0) : ℝ × ℝ) ∈ posLorentzCone := by
    rw [mem_posLorentzCone_iff, lorentzPlaneQuad_apply]; norm_num
  have hcol : Collinear ℝ ({0, ((1, 0) : ℝ × ℝ), (2, 0)} : Set (ℝ × ℝ)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨0, (1, 0), fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
      exact ⟨2, by ext <;> simp⟩]
  have h0 : (0 : ℝ × ℝ) ∉ segment ℝ ((1, 0) : ℝ × ℝ) (2, 0) :=
    (zero_notMem_segment_iff_exists_pos_smul hP₁ hP₂ hcol).mpr ⟨2, by norm_num, by ext <;> simp⟩
  have hseg_sp := (isSpacelikeC1On_and_mapsTo_segmentCurve_of_zero_notMem hP₁ hP₂
    (by intro h; norm_num [Prod.ext_iff] at h) hcol h0).2.1
  have hval : lorentzAlphaEnergy (-1) 0 1 (segmentCurve (1, 0) (2, 0)) = Real.log 2 := by
    simpa using lorentzAlphaEnergy_segmentCurve_unit_right (-1) (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨hP₁, hP₂, hcol, h0, hseg_sp, hval, fun γ hγ h0γ h1γ ↦ hval ▸
    (lorentzAlphaEnergy_le_segmentCurve_of_zero_notMem (-1) hP₁ hP₂ hcol h0 zero_lt_one hγ
      h0γ h1γ).2.2.1⟩

end Papers.arxiv_2508_17314
end
