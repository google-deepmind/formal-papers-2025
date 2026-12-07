module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Measure transport via
   pseudo-cones", arXiv:2503.10449, https://arxiv.org/abs/2503.10449. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Basic
public import PaperLib.Geometry.Convex.PseudoCone.Radial
public import PaperLib.Geometry.Convex.PseudoCone.SphericalMap
public import PaperLib.Geometry.Convex.PseudoCone.Wulff

/-!
# Pseudo-Conjugate Duality, Convexification, and Pseudo-Subdifferentials

This module formalizes Section 2 of Rolf Schneider's *"Measure transport via
pseudo-cones"* (`arXiv:2503.10449v2`) under standard Lean axioms:

- **Support–radial duality `(M1)`–`(M2)`**:
  `Papers.arxiv_2503_10449.absPseudoSupportFun_eq_sInf_omegaCone`,
  `Papers.arxiv_2503_10449.absPseudoSupportFun_eq_iInf_omegaCone`,
  `Papers.arxiv_2503_10449.absPseudoSupportFun_eq_inv_pseudoRadialFun_copolar`,
  `Papers.arxiv_2503_10449.pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar`,
  `Papers.arxiv_2503_10449.pseudoRadialFun_eq_inv_iInf_copolar`.
- **Convexification `(M3)`–`(M5)`**:
  `Papers.arxiv_2503_10449.IsBoundedAwayFromZero`,
  `Papers.arxiv_2503_10449.convexify`,
  `Papers.arxiv_2503_10449.isCPseudoCone_convexify`,
  `Papers.arxiv_2503_10449.pseudoRadialFun_convexify_le`,
  `Papers.arxiv_2503_10449.convexify_pseudoRadialFun`,
  `Papers.arxiv_2503_10449.absPseudoSupportFun_convexify`.
- **Pseudo-conjugate involution `(M6)`–`(M7)`**:
  `Papers.arxiv_2503_10449.pseudoConjugate`,
  `Papers.arxiv_2503_10449.isBoundedAwayFromZero_pseudoConjugate`,
  `Papers.arxiv_2503_10449.pseudoConjugate_eq_pseudoRadialFun_copolar_convexify`,
  `Papers.arxiv_2503_10449.pseudoConjugate_pseudoRadialFun`,
  `Papers.arxiv_2503_10449.pseudoConjugate_pseudoConjugate_eq_pseudoRadialFun_convexify`,
  `Papers.arxiv_2503_10449.pseudoConjugate_pseudoConjugate_le`,
  `Papers.arxiv_2503_10449.pseudoConjugate_pseudoConjugate_eq_iff`,
  `Papers.arxiv_2503_10449.pseudoConjugate_three`,
  `Papers.arxiv_2503_10449.pseudoConjugate_three_dual`.
- **Pseudo-subdifferentials and Fenchel–Young characterization `(M8)`–`(M9)`, Lemma 2.1**:
  `Papers.arxiv_2503_10449.pseudoSubdiff`,
  `Papers.arxiv_2503_10449.revPseudoSubdiff`,
  `Papers.arxiv_2503_10449.measurableSet_pseudoSubdiff`,
  `Papers.arxiv_2503_10449.measurableSet_revPseudoSubdiff`,
  `Papers.arxiv_2503_10449.mem_pseudoSubdiff_copolar_iff`,
  `Papers.arxiv_2503_10449.mul_pseudoConjugate_ge_inv_abs_inner`,
  `Papers.arxiv_2503_10449.mul_pseudoConjugate_eq_inv_abs_inner_iff`.

## Main declarations

- `Papers.arxiv_2503_10449.absPseudoSupportFun_eq_sInf_omegaCone`,
  `Papers.arxiv_2503_10449.absPseudoSupportFun_eq_iInf_omegaCone`,
  `Papers.arxiv_2503_10449.absPseudoSupportFun_eq_inv_pseudoRadialFun_copolar`,
  `Papers.arxiv_2503_10449.pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar`,
  `Papers.arxiv_2503_10449.pseudoRadialFun_eq_inv_iInf_copolar`.
- `Papers.arxiv_2503_10449.IsBoundedAwayFromZero`,
  `Papers.arxiv_2503_10449.isBoundedAwayFromZero_pseudoRadialFun`,
  `Papers.arxiv_2503_10449.convexify`,
  `Papers.arxiv_2503_10449.isCPseudoCone_convexify`,
  `Papers.arxiv_2503_10449.pseudoRadialFun_convexify_le`,
  `Papers.arxiv_2503_10449.convexify_pseudoRadialFun`,
  `Papers.arxiv_2503_10449.absPseudoSupportFun_convexify`.
- `Papers.arxiv_2503_10449.pseudoConjugate`,
  `Papers.arxiv_2503_10449.isBoundedAwayFromZero_pseudoConjugate`,
  `Papers.arxiv_2503_10449.pseudoConjugate_eq_pseudoRadialFun_copolar_convexify`,
  `Papers.arxiv_2503_10449.pseudoConjugate_pseudoRadialFun`,
  `Papers.arxiv_2503_10449.pseudoConjugate_pseudoConjugate_eq_pseudoRadialFun_convexify`,
  `Papers.arxiv_2503_10449.pseudoConjugate_pseudoConjugate_le`,
  `Papers.arxiv_2503_10449.pseudoConjugate_pseudoConjugate_eq_iff`,
  `Papers.arxiv_2503_10449.pseudoConjugate_three`,
  `Papers.arxiv_2503_10449.pseudoConjugate_three_dual`.
- `Papers.arxiv_2503_10449.pseudoSubdiff`,
  `Papers.arxiv_2503_10449.revPseudoSubdiff`,
  `Papers.arxiv_2503_10449.measurableSet_pseudoSubdiff`,
  `Papers.arxiv_2503_10449.measurableSet_revPseudoSubdiff`,
  `Papers.arxiv_2503_10449.mem_pseudoSubdiff_copolar_iff`,
  `Papers.arxiv_2503_10449.mul_pseudoConjugate_ge_inv_abs_inner`,
  `Papers.arxiv_2503_10449.mul_pseudoConjugate_eq_inv_abs_inner_iff`.

## Source correspondence

`Transport.pseudocones.tex`, Section 2:
- `\label{M1}`: `absPseudoSupportFun_eq_sInf_omegaCone`, `absPseudoSupportFun_eq_iInf_omegaCone`.
- `\label{M2}`: `pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar`,
  `pseudoRadialFun_eq_inv_iInf_copolar`.
- `\label{M3}`, `\label{M5}`: `convexify`, `isCPseudoCone_convexify`,
  `pseudoRadialFun_convexify_le`, `convexify_pseudoRadialFun`, `absPseudoSupportFun_convexify`.
- `\label{M6}`, `\label{M7}`: `pseudoConjugate`,
  `pseudoConjugate_eq_pseudoRadialFun_copolar_convexify`, `pseudoConjugate_pseudoRadialFun`,
  `pseudoConjugate_pseudoConjugate_le`, `pseudoConjugate_pseudoConjugate_eq_iff`,
  `pseudoConjugate_three`.
- `\label{M8}`, `\label{L2.1}`: `pseudoSubdiff`, `revPseudoSubdiff`,
  `mem_pseudoSubdiff_copolar_iff`, `mul_pseudoConjugate_ge_inv_abs_inner`,
  `mul_pseudoConjugate_eq_inv_abs_inner_iff`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_10449

/-! ### Private analytic and geometric helpers -/

private lemma unitOfNeZero_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma nontrivial_of_isPseudoCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK : Convex.IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

private lemma sphere_mem_polarCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ closure (Convex.omegaDualCone C)) : u.1 ∈ Convex.polarCone C :=
  closure_minimal (s := Convex.omegaDualCone C)
    (t := (Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' (Convex.polarCone C : Set E))
    (fun _ hw ↦ Set.mem_preimage.mpr (interior_subset (Convex.mem_omegaDualCone.mp hw)))
    ((Convex.polarCone C).isClosed.preimage continuous_subtype_val) hu

private lemma exists_pos_mul_norm_le_neg_inner_of_mem_omegaDualCone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {u : Metric.sphere (0 : E) 1} (hu : u ∈ Convex.omegaDualCone C) :
    ∃ a > 0, ∀ y ∈ (C : Set E), a * ‖y‖ ≤ -⟪y, u.1⟫ := by
  have hu' : -(-u.1) ∈ interior (Convex.polarCone C : Set E) := by
    rw [neg_neg]
    exact Convex.mem_omegaDualCone.mp hu
  obtain ⟨a, ha, hbound⟩ := Convex.exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone hu'
  refine ⟨a, ha, fun y hy ↦ ?_⟩
  simpa [inner_neg_right] using hbound y hy

/-! ### Section 1: Support–radial duality `(M1)`–`(M2)` -/

section SupportRadialEquations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Formula `(M1)` (set-infimum form): for a $C$-pseudo-cone `K` with `interior C` nonempty and
`u ∈ closure (Convex.omegaDualCone C)`,
`absPseudoSupportFun K u.1 = sInf {r | ∃ v ∈ Convex.omegaCone C,
  r = |⟪v.1, u.1⟫| * Convex.pseudoRadialFun K v.1}`. -/
theorem absPseudoSupportFun_eq_sInf_omegaCone {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) (hint : (interior (C : Set E)).Nonempty)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (Convex.omegaDualCone C)) :
    Convex.absPseudoSupportFun K u.1 =
      sInf ((fun v : Metric.sphere (0 : E) 1 ↦
        |⟪v.1, u.1⟫| * Convex.pseudoRadialFun K v.1) '' Convex.omegaCone C) := by
  have huP : u.1 ∈ Convex.polarCone C := sphere_mem_polarCone hu
  have himg : ((fun v : Metric.sphere (0 : E) 1 ↦
      -(⟪u.1, v.1⟫ * Convex.pseudoRadialFun K v.1)) '' Convex.omegaCone C) =
      (fun v : Metric.sphere (0 : E) 1 ↦
        |⟪v.1, u.1⟫| * Convex.pseudoRadialFun K v.1) '' Convex.omegaCone C := by
    ext r
    simp only [mem_image]
    constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩
    · have hnonpos : ⟪v.1, u.1⟫ ≤ 0 := by
        rw [real_inner_comm]
        exact Convex.mem_polarCone.mp huP v.1 (interior_subset hv)
      rw [abs_of_nonpos hnonpos, real_inner_comm u.1 v.1, neg_mul]
    · have hnonpos : ⟪v.1, u.1⟫ ≤ 0 := by
        rw [real_inner_comm]
        exact Convex.mem_polarCone.mp huP v.1 (interior_subset hv)
      rw [abs_of_nonpos hnonpos, real_inner_comm u.1 v.1, neg_mul]
  have heq_neg : ((fun v : Metric.sphere (0 : E) 1 ↦
      -(⟪u.1, v.1⟫ * Convex.pseudoRadialFun K v.1)) '' Convex.omegaCone C) =
      (-((fun v : Metric.sphere (0 : E) 1 ↦
        ⟪u.1, v.1⟫ * Convex.pseudoRadialFun K v.1) '' Convex.omegaCone C)) := by
    ext r
    simp only [mem_image, Set.mem_neg]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, by ring⟩
    · rintro ⟨v, hv, h⟩; exact ⟨v, hv, by linarith⟩
  rw [Convex.absPseudoSupportFun_def, Convex.pseudoSupportFun_eq_sSup_omegaCone hK hint hu,
    ← Real.sInf_neg, ← heq_neg, himg]

/-- Formula `(M1)` (`iInf` over `Convex.omegaCone C`): for a $C$-pseudo-cone `K` with
`interior C` nonempty and `u ∈ closure (Convex.omegaDualCone C)`,
`absPseudoSupportFun K u.1 = ⨅ v : Convex.omegaCone C, |⟪v.1.1, u.1⟫| * pseudoRadialFun K v.1.1`. -/
theorem absPseudoSupportFun_eq_iInf_omegaCone {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) (hint : (interior (C : Set E)).Nonempty)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (Convex.omegaDualCone C)) :
    Convex.absPseudoSupportFun K u.1 =
      ⨅ v : Convex.omegaCone C, |⟪v.1.1, u.1⟫| * Convex.pseudoRadialFun K v.1.1 := by
  have himg : Set.range (fun v : Convex.omegaCone C ↦
      |⟪v.1.1, u.1⟫| * Convex.pseudoRadialFun K v.1.1) =
      (fun v : Metric.sphere (0 : E) 1 ↦
        |⟪v.1, u.1⟫| * Convex.pseudoRadialFun K v.1) '' Convex.omegaCone C := by
    ext r; simp
  rw [absPseudoSupportFun_eq_sInf_omegaCone hK hint hu, ← himg]
  rfl

/-- Copolar reciprocity identity: on `Convex.omegaDualCone C`, the unsigned support function of
`K` is the reciprocal of the radial function of `Convex.copolar K`. -/
theorem absPseudoSupportFun_eq_inv_pseudoRadialFun_copolar {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ Convex.omegaDualCone C) :
    Convex.absPseudoSupportFun K u.1 =
      (Convex.pseudoRadialFun (Convex.copolar K) u.1)⁻¹ := by
  have hKstar := Convex.isCPseudoCone_copolar hsal hK
  have hu_dom : u.1 ∈ Convex.radialConeDomain (Convex.polarCone C) (Convex.copolar K) :=
    Convex.interior_cone_subset_radialConeDomain hKstar hu
  obtain ⟨hr_pos, hr_mem, _⟩ := Convex.exists_smul_eq_pseudoRadialFun hKstar.isPseudoCone hu_dom
  have hsup_pos := Convex.absPseudoSupportFun_pos hK hu
  have hmem_star : ∀ r : ℝ, 0 < r →
      (r • u.1 ∈ Convex.copolar K ↔ (Convex.absPseudoSupportFun K u.1)⁻¹ ≤ r) := fun r hr ↦ by
    rw [Convex.mem_copolar]
    have hiff : (∀ y ∈ K, ⟪r • u.1, y⟫ ≤ -1) ↔ ∀ y ∈ K, ⟪u.1, y⟫ ≤ -r⁻¹ := by
      refine forall₂_congr fun y _ ↦ ?_
      rw [real_inner_smul_left]
      exact ⟨fun h ↦ by
        have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, mul_neg, mul_one] at this,
        fun h ↦ by
          have := mul_le_mul_of_nonneg_left h hr.le
          rwa [mul_neg, mul_inv_cancel₀ hr.ne'] at this⟩
    rw [hiff, ← Convex.pseudoSupportFun_le_iff hK.nonempty hK.subset (interior_subset hu),
      ← neg_le_neg_iff, neg_neg, ← Convex.absPseudoSupportFun_def]
    exact ⟨fun h ↦ inv_le_of_inv_le₀ hr h, fun h ↦ inv_le_of_inv_le₀ hsup_pos h⟩
  have hle₁ : (Convex.absPseudoSupportFun K u.1)⁻¹ ≤
      Convex.pseudoRadialFun (Convex.copolar K) u.1 :=
    (hmem_star _ hr_pos).mp hr_mem
  have hle₂ : Convex.pseudoRadialFun (Convex.copolar K) u.1 ≤
      (Convex.absPseudoSupportFun K u.1)⁻¹ := by
    rw [← Convex.smul_mem_iff_pseudoRadialFun_le hKstar.isPseudoCone hu_dom
      (inv_pos.mpr hsup_pos)]
    exact (hmem_star _ (inv_pos.mpr hsup_pos)).mpr le_rfl
  rw [← le_antisymm hle₁ hle₂, inv_inv]

/-- Copolar radial reciprocity: on `Convex.omegaCone C`, the radial function of `K` is the
reciprocal of the unsigned support function of `Convex.copolar K`. -/
theorem pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ Convex.omegaCone C) :
    Convex.pseudoRadialFun K v.1 =
      (Convex.absPseudoSupportFun (Convex.copolar K) v.1)⁻¹ := by
  have hKstar := Convex.isCPseudoCone_copolar hsal hK
  have hsal_star : ((Convex.polarCone C : PointedCone ℝ E) : ConvexCone ℝ E).Salient :=
    Convex.salient_polarCone_of_interior_nonempty hint
  have hv_om : v ∈ Convex.omegaDualCone (Convex.polarCone C) := by
    rw [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone]
    exact hv
  have h := absPseudoSupportFun_eq_inv_pseudoRadialFun_copolar hsal_star hKstar hv_om
  rw [Convex.copolar_copolar hsal hK] at h
  rw [h, inv_inv]

/-- Formula `(M2)` (dual representation of `pseudoRadialFun`): on `Convex.omegaCone C`,
`pseudoRadialFun K v.1 = (⨅ u : Convex.omegaDualCone C,
  |⟪v.1, u.1.1⟫| / absPseudoSupportFun K u.1.1)⁻¹`. -/
theorem pseudoRadialFun_eq_inv_iInf_copolar {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ Convex.omegaCone C) :
    Convex.pseudoRadialFun K v.1 =
      (⨅ u : Convex.omegaDualCone C,
        |⟪v.1, u.1.1⟫| / Convex.absPseudoSupportFun K u.1.1)⁻¹ := by
  have hKstar := Convex.isCPseudoCone_copolar hsal hK
  have hint_star : (interior (Convex.polarCone C : Set E)).Nonempty :=
    Convex.interior_polarCone_nonempty_of_salient hsal
  have hv_cl : v ∈ closure (Convex.omegaDualCone (Convex.polarCone C)) := by
    rw [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone]
    exact subset_closure hv
  have hM1 := absPseudoSupportFun_eq_iInf_omegaCone hKstar hint_star hv_cl
  have hcongr : (fun u : Convex.omegaCone (Convex.polarCone C) ↦
      |⟪u.1.1, v.1⟫| * Convex.pseudoRadialFun (Convex.copolar K) u.1.1) =
      (fun u : Convex.omegaCone (Convex.polarCone C) ↦
        |⟪v.1, u.1.1⟫| / Convex.absPseudoSupportFun K u.1.1) := by
    ext u
    have hu_om : u.1 ∈ Convex.omegaDualCone C := by
      rw [Convex.omegaDualCone_eq_omegaCone_polarCone]; exact u.2
    have hinv : (Convex.absPseudoSupportFun K u.1.1)⁻¹ =
        Convex.pseudoRadialFun (Convex.copolar K) u.1.1 := by
      rw [absPseudoSupportFun_eq_inv_pseudoRadialFun_copolar hsal hK hu_om, inv_inv]
    rw [div_eq_mul_inv, hinv, real_inner_comm u.1.1 v.1]
  have h1 : Convex.absPseudoSupportFun (Convex.copolar K) v.1 =
      ⨅ u : Convex.omegaDualCone C, |⟪v.1, u.1.1⟫| / Convex.absPseudoSupportFun K u.1.1 := by
    have hM1' : Convex.absPseudoSupportFun (Convex.copolar K) v.1 =
        ⨅ u : Convex.omegaCone (Convex.polarCone C),
          |⟪u.1.1, v.1⟫| * Convex.pseudoRadialFun (Convex.copolar K) u.1.1 := hM1
    rw [hcongr] at hM1'
    exact hM1'
  rw [pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar hsal hint hK hv, h1]

end SupportRadialEquations

/-! ### Section 2: Convexification `(M3)`–`(M5)` and pseudo-conjugate `(M6)`–`(M7)` -/

section ConvexificationAndConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive function bounded away from zero on `Convex.omegaCone C`: there exists `c > 0`
such that `c ≤ f v` for all `v ∈ Convex.omegaCone C`. -/
def IsBoundedAwayFromZero (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Convex.omegaCone C, c ≤ f v

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `IsBoundedAwayFromZero`. -/
theorem isBoundedAwayFromZero_def (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) :
    IsBoundedAwayFromZero C f = ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Convex.omegaCone C, c ≤ f v := rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem isBoundedAwayFromZero_iff {C : ProperCone ℝ E}
    {f : Metric.sphere (0 : E) 1 → ℝ} :
    IsBoundedAwayFromZero C f ↔ ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Convex.omegaCone C, c ≤ f v := Iff.rfl

/-- Any $C$-pseudo-cone `K` has its radial function bounded away from zero on
`Convex.omegaCone C`. -/
theorem isBoundedAwayFromZero_pseudoRadialFun {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) :
    IsBoundedAwayFromZero C (fun v ↦ Convex.pseudoRadialFun K v.1) := by
  refine ⟨Convex.pseudoConeDist K, hK.isPseudoCone.pseudoConeDist_pos, fun v hv ↦ ?_⟩
  obtain ⟨_, hr_mem, _⟩ := Convex.exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (Convex.interior_cone_subset_radialConeDomain hK hv)
  have hle := Convex.pseudoConeDist_le_norm hr_mem
  rwa [norm_smul, Real.norm_of_nonneg (Convex.pseudoRadialFun_nonneg K v.1),
    norm_eq_of_mem_sphere v, mul_one] at hle

/-- **Convexification `(M3)`**: the closed convex hull of the radial rays
$\{r v \mid v \in \Omega_C,\; r \ge f(v)\}$ inside $C$. -/
def convexify (C : ProperCone ℝ E) (f : Metric.sphere (0 : E) 1 → ℝ) : Set E :=
  closure (convexHull ℝ {y : E | ∃ v ∈ Convex.omegaCone C, ∃ r : ℝ, f v ≤ r ∧ y = r • v.1})

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `convexify`. -/
theorem convexify_def (C : ProperCone ℝ E) (f : Metric.sphere (0 : E) 1 → ℝ) :
    convexify C f =
      closure (convexHull ℝ
        {y : E | ∃ v ∈ Convex.omegaCone C, ∃ r : ℝ, f v ≤ r ∧ y = r • v.1}) := rfl

omit [FiniteDimensional ℝ E] in
private lemma generators_subset_cone {C : ProperCone ℝ E}
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : ∀ v ∈ Convex.omegaCone C, 0 < f v) :
    {y : E | ∃ v ∈ Convex.omegaCone C, ∃ r : ℝ, f v ≤ r ∧ y = r • v.1} ⊆ (C : Set E) := by
  rintro y ⟨v, hv, r, hr, rfl⟩
  exact C.smul_mem (interior_subset hv) ((hf v hv).le.trans hr)

omit [FiniteDimensional ℝ E] in
private lemma generators_smul_mem {C : ProperCone ℝ E}
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : ∀ v ∈ Convex.omegaCone C, 0 < f v)
    {y : E} (hy : y ∈ {y : E | ∃ v ∈ Convex.omegaCone C, ∃ r : ℝ, f v ≤ r ∧ y = r • v.1})
    {t : ℝ} (ht : 1 ≤ t) :
    t • y ∈ {y : E | ∃ v ∈ Convex.omegaCone C, ∃ r : ℝ, f v ≤ r ∧ y = r • v.1} := by
  rcases hy with ⟨v, hv, r, hr, rfl⟩
  have hpos : 0 < f v := hf v hv
  refine ⟨v, hv, t * r, ?_, smul_smul t r v.1⟩
  nlinarith

/-- For any function `f` bounded away from zero on `Convex.omegaCone C` in a nontrivial space
`E`, when `C` is salient and has nonempty interior, `convexify C f` is a $C$-pseudo-cone. -/
theorem isCPseudoCone_convexify [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f) :
    Convex.IsCPseudoCone C (convexify C f) := by
  obtain ⟨c, hc_pos, hc_le⟩ := hf_bdd
  have hf_pos : ∀ v ∈ Convex.omegaCone C, 0 < f v := fun v hv ↦ lt_of_lt_of_le hc_pos (hc_le v hv)
  obtain ⟨e₀, he₀_norm, he₀_intC, hne₀_intP⟩ :=
    Convex.exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  have he₀_om : (⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩ : Metric.sphere (0 : E) 1) ∈
      Convex.omegaCone C := he₀_intC
  obtain ⟨c₁, hc₁_pos, hbound⟩ :=
    Convex.exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone
      (by simpa using hne₀_intP)
  let S : Set E := {y : E | ∃ v ∈ Convex.omegaCone C, ∃ r : ℝ, f v ≤ r ∧ y = r • v.1}
  have hS_ne : S.Nonempty := by
    let v₀ : Metric.sphere (0 : E) 1 := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
    exact ⟨f v₀ • e₀, v₀, he₀_om, f v₀, le_rfl, rfl⟩
  have hS_axis : ∀ y ∈ S, c₁ * c ≤ ⟪y, e₀⟫ := by
    rintro _ ⟨v, hv, r, hr, rfl⟩
    have h1 : c₁ * ‖v.1‖ ≤ ⟪v.1, e₀⟫ := hbound v.1 (interior_subset hv)
    rw [norm_eq_of_mem_sphere v, mul_one] at h1
    have hr_ge : c ≤ r := (hc_le v hv).trans hr
    rw [real_inner_smul_left]
    nlinarith
  have hK_axis : ∀ y ∈ convexify C f, c₁ * c ≤ ⟪y, e₀⟫ := by
    have hsub : convexHull ℝ S ⊆ {y : E | c₁ * c ≤ ⟪y, e₀⟫} :=
      convexHull_min hS_axis (fun x hx y hy a b ha hb hab ↦ by
        change c₁ * c ≤ ⟪a • x + b • y, e₀⟫
        have hx' : c₁ * c ≤ ⟪x, e₀⟫ := hx
        have hy' : c₁ * c ≤ ⟪y, e₀⟫ := hy
        have hax : a * (c₁ * c) ≤ a * ⟪x, e₀⟫ := mul_le_mul_of_nonneg_left hx' ha
        have hby : b * (c₁ * c) ≤ b * ⟪y, e₀⟫ := mul_le_mul_of_nonneg_left hy' hb
        have hlin : a * (c₁ * c) + b * (c₁ * c) = c₁ * c := by rw [← add_mul, hab, one_mul]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        linarith)
    exact closure_minimal hsub (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have hK_ne : (convexify C f).Nonempty :=
    hS_ne.mono ((subset_convexHull ℝ S).trans subset_closure)
  have hK_closed : IsClosed (convexify C f) := isClosed_closure
  have hK_conv : Convex ℝ (convexify C f) := (convex_convexHull ℝ S).closure
  have hK_zero : (0 : E) ∉ convexify C f := fun h0 ↦ by
    have h1 := hK_axis 0 h0
    rw [inner_zero_left] at h1
    linarith [mul_pos hc₁_pos hc_pos]
  have hK_smul : ∀ y ∈ convexify C f, ∀ t : ℝ, 1 ≤ t → t • y ∈ convexify C f := by
    intro y hy t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hmap : Homeomorph.smulOfNeZero t ht_pos.ne' '' convexHull ℝ S ⊆ convexHull ℝ S := by
      have hlin : (LinearMap.lsmul ℝ E t) '' convexHull ℝ S =
          convexHull ℝ ((LinearMap.lsmul ℝ E t) '' S) :=
        (LinearMap.lsmul ℝ E t).image_convexHull S
      have h1 : (Homeomorph.smulOfNeZero t ht_pos.ne' : E → E) = (LinearMap.lsmul ℝ E t) := rfl
      rw [h1, hlin]
      refine convexHull_mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact generators_smul_mem hf_pos hz ht
    have himg : Homeomorph.smulOfNeZero t ht_pos.ne' '' closure (convexHull ℝ S) =
        closure (Homeomorph.smulOfNeZero t ht_pos.ne' '' convexHull ℝ S) :=
      (Homeomorph.smulOfNeZero t ht_pos.ne').image_closure _
    have hsub_cl : Homeomorph.smulOfNeZero t ht_pos.ne' '' convexify C f ⊆ convexify C f := by
      change Homeomorph.smulOfNeZero t ht_pos.ne' '' closure (convexHull ℝ S) ⊆
        closure (convexHull ℝ S)
      rw [himg]
      exact closure_mono hmap
    exact hsub_cl ⟨y, hy, rfl⟩
  have hK_sub_C : convexify C f ⊆ (C : Set E) :=
    closure_minimal (convexHull_min (generators_subset_cone hf_pos) C.convex) C.isClosed
  have hv_rec : ∀ v ∈ Convex.omegaCone C, ∀ y ∈ convexify C f, ∀ t : ℝ, 0 ≤ t →
      y + t • v.1 ∈ convexify C f := by
    intro v hv y hy t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hy
    · have htend : Tendsto (fun n : ℕ ↦
          (1 - (((n : ℝ) + 1)⁻¹ : ℝ)) • y + (((n : ℝ) + 1)⁻¹ : ℝ) •
            ((max (f v) (t * ((n : ℝ) + 1))) • v.1)) atTop (𝓝 (y + t • v.1)) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) • y) atTop (𝓝 y) := by
          have h1' : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) • y) atTop
              (𝓝 ((1 - (0 : ℝ)) • y)) :=
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul tendsto_const_nhds
          simpa using h1'
        have h2 : Tendsto (fun n : ℕ ↦
            (((n : ℝ) + 1)⁻¹ * max (f v) (t * ((n : ℝ) + 1))) • v.1) atTop (𝓝 (t • v.1)) := by
          obtain ⟨N, hN⟩ := exists_nat_gt (f v / t)
          have hev : ∀ᶠ n : ℕ in atTop,
              (((n : ℝ) + 1)⁻¹ * max (f v) (t * ((n : ℝ) + 1))) • v.1 = t • v.1 := by
            filter_upwards [eventually_ge_atTop N] with n hn
            have hn_gt : f v / t < (n : ℝ) + 1 := by
              have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              linarith
            have hle_max : f v ≤ t * ((n : ℝ) + 1) := (div_lt_iff₀' ht_pos).mp hn_gt |>.le
            rw [max_eq_right hle_max]
            have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hs : ((n : ℝ) + 1)⁻¹ * (t * ((n : ℝ) + 1)) = t := by
              field_simp [hn_pos.ne']
            rw [hs]
          exact tendsto_const_nhds.congr' (hev.mono fun n h ↦ h.symm)
        simpa [smul_smul] using h1.add h2
      refine hK_closed.mem_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hinv_nonneg : 0 ≤ ((n : ℝ) + 1)⁻¹ := (inv_pos.mpr hpos).le
      have hle_one : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      have hinv_le1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hle_one
      have hgen : max (f v) (t * ((n : ℝ) + 1)) • v.1 ∈ convexify C f :=
        subset_closure <| subset_convexHull ℝ S ⟨v, hv, max (f v) (t * ((n : ℝ) + 1)),
          le_max_left _ _, rfl⟩
      exact hK_conv hy hgen (sub_nonneg.mpr hinv_le1) hinv_nonneg (sub_add_cancel 1 _)
  refine ⟨⟨hK_ne, hK_closed, hK_conv, hK_zero, hK_smul⟩, ?_⟩
  ext w
  rw [Set.mem_recessionCone, ProperCone.mem_toPointedCone]
  refine ⟨fun hw ↦ ?_, fun hw y hy t ht ↦ ?_⟩
  · obtain ⟨y₀, hy₀⟩ := hK_ne
    have hray : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • y₀ + w ∈ (C : Set E) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmem := hw y₀ hy₀ ((n : ℝ) + 1) hpos.le
      have hC := C.smul_mem (hK_sub_C hmem) (inv_nonneg.mpr hpos.le)
      rwa [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hC
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • y₀ + w) atTop (𝓝 w) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (hinv.smul_const y₀).add tendsto_const_nhds
    exact C.isClosed.mem_of_tendsto htend (Eventually.of_forall hray)
  · have hw_cl : w ∈ closure {z : E | ∃ v ∈ Convex.omegaCone C, ∃ r : ℝ, 0 < r ∧ z = r • v.1} := by
      rcases eq_or_ne w 0 with rfl | hw0
      · obtain ⟨v₀, hv₀⟩ := show (Convex.omegaCone C).Nonempty from
          ⟨⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩, he₀_om⟩
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨(ε / 2) • v₀.1, ⟨v₀, hv₀, ε / 2, half_pos hε, rfl⟩, ?_⟩
        rw [dist_zero_left, norm_smul,
          Real.norm_of_nonneg (half_pos hε).le, norm_eq_of_mem_sphere v₀, mul_one]
        exact half_lt_self hε
      · obtain ⟨p, hp⟩ := hint
        rw [Metric.mem_closure_iff]
        intro ε hε
        let wt : ℝ → E := fun s ↦ (1 - s) • w + s • p
        have hwt_cont : Continuous wt := by fun_prop
        have hwt0 : wt 0 = w := by simp [wt]
        have hball : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), wt s ∈ Metric.ball w ε :=
          hwt_cont.continuousAt.preimage_mem_nhds (by rw [hwt0]; exact Metric.ball_mem_nhds w hε)
        have hne_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), wt s ≠ 0 := by
          filter_upwards [hwt_cont.norm.continuousAt.eventually
            (Ioi_mem_nhds (by rw [hwt0]; exact norm_pos_iff.mpr hw0 : 0 < ‖wt 0‖))] with s hs h0
          simp [h0] at hs
        obtain ⟨s, ⟨hs_ball, hs_ne⟩, hs_ioo⟩ :=
          ((hball.and hne_ev).filter_mono nhdsWithin_le_nhds |>.and
            (Ioo_mem_nhdsGT zero_lt_one)).exists
        have hwt_int : wt s ∈ interior (C : Set E) := by
          have h1 : (1 - s) • w ∈ C := C.smul_mem hw (sub_nonneg.mpr hs_ioo.2.le)
          have h2 : s • p ∈ interior (C : Set E) :=
            interior_maximal
              (by rintro _ ⟨q, hq, rfl⟩; exact C.smul_mem (interior_subset hq) hs_ioo.1.le)
              ((Homeomorph.smulOfNeZero s hs_ioo.1.ne').isOpenMap _ isOpen_interior) ⟨p, hp, rfl⟩
          exact interior_maximal (by rintro _ ⟨q, hq, rfl⟩; exact C.add_mem h1 (interior_subset hq))
            (isOpen_interior.vadd ((1 - s) • w)) ⟨s • p, h2, rfl⟩
        have hwt_norm_pos : 0 < ‖wt s‖ := norm_pos_iff.mpr hs_ne
        let vs : Metric.sphere (0 : E) 1 :=
          ⟨‖wt s‖⁻¹ • wt s, mem_sphere_zero_iff_norm.mpr (unitOfNeZero_norm hs_ne)⟩
        have hvs_om : vs ∈ Convex.omegaCone C :=
          interior_maximal
            (by rintro _ ⟨q, hq, rfl⟩
                exact C.smul_mem (interior_subset hq) (inv_pos.mpr hwt_norm_pos).le)
            ((Homeomorph.smulOfNeZero ‖wt s‖⁻¹ (inv_ne_zero hwt_norm_pos.ne')).isOpenMap _
              isOpen_interior)
            ⟨wt s, hwt_int, rfl⟩
        refine ⟨wt s, ⟨vs, hvs_om, ‖wt s‖, hwt_norm_pos, ?_⟩, ?_⟩
        · change wt s = ‖wt s‖ • (‖wt s‖⁻¹ • wt s)
          rw [smul_smul, mul_inv_cancel₀ hwt_norm_pos.ne', one_smul]
        · simpa [dist_comm] using hs_ball
    rw [Metric.mem_closure_iff] at hw_cl
    have hmem_cl : y + t • w ∈ closure (convexify C f) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact ⟨y, hy, by simpa using hε⟩
      · obtain ⟨u, ⟨v, hv, r, hr_pos, rfl⟩, hu_dist⟩ := hw_cl (ε / t) (div_pos hε ht_pos)
        refine ⟨y + (t * r) • v.1, hv_rec v hv y hy (t * r) (mul_pos ht_pos hr_pos).le, ?_⟩
        have hdiff : (y + t • w) - (y + (t * r) • v.1) = t • (w - r • v.1) := by
          rw [smul_sub, smul_smul]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
        rw [dist_eq_norm] at hu_dist
        have hmul := mul_lt_mul_of_pos_left hu_dist ht_pos
        rwa [mul_div_cancel₀ _ ht_pos.ne'] at hmul
    rwa [hK_closed.closure_eq] at hmem_cl

/-- Property `(M4)` (radial monotonicity of convexification): `pseudoRadialFun (convexify C f) v.1
≤ f v` for every `v ∈ Convex.omegaCone C` whenever `f` is bounded away from zero on
`Convex.omegaCone C`. -/
theorem pseudoRadialFun_convexify_le [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ Convex.omegaCone C) :
    Convex.pseudoRadialFun (convexify C f) v.1 ≤ f v := by
  obtain ⟨c, hc_pos, hc_le⟩ := hf_bdd
  have hf_pos : 0 < f v := lt_of_lt_of_le hc_pos (hc_le v hv)
  have hK := isCPseudoCone_convexify hsal hint ⟨c, hc_pos, hc_le⟩
  rw [← Convex.smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone
    (Convex.interior_cone_subset_radialConeDomain hK hv) hf_pos]
  exact subset_closure <| subset_convexHull ℝ _ ⟨v, hv, f v, le_rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Property `(M4)` (convexification of a pseudo-cone's radial function recovers the pseudo-cone):
`convexify C (fun v ↦ Convex.pseudoRadialFun K v.1) = K`. -/
theorem convexify_pseudoRadialFun {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    convexify C (fun v ↦ Convex.pseudoRadialFun K v.1) = K := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  let S : Set E := {y : E | ∃ v ∈ Convex.omegaCone C,
    ∃ r : ℝ, Convex.pseudoRadialFun K v.1 ≤ r ∧ y = r • v.1}
  have hS_sub : S ⊆ K := by
    rintro y ⟨v, hv, r, hr, rfl⟩
    have hv_dom := Convex.interior_cone_subset_radialConeDomain hK hv
    have hr_pos : 0 < r :=
      lt_of_lt_of_le (Convex.exists_smul_eq_pseudoRadialFun hK.isPseudoCone hv_dom).1 hr
    exact (Convex.smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone hv_dom hr_pos).mpr hr
  refine subset_antisymm (closure_minimal (convexHull_min hS_sub hK.convex) hK.isClosed) ?_
  intro y hy
  obtain ⟨p, hp⟩ := hK.interior_nonempty hint
  have htend : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) • y + ((n : ℝ) + 1)⁻¹ • p)
      atTop (𝓝 y) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) • y) atTop
        (𝓝 ((1 - (0 : ℝ)) • y)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • p) atTop (𝓝 ((0 : ℝ) • p)) :=
      hinv.smul_const p
    simpa using h1.add h2
  have hS_int : interior K ⊆ S := by
    intro z hz
    have hz_intC : z ∈ interior (C : Set E) := interior_mono hK.subset hz
    have hz_ne : z ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ interior_subset hz)
    have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    let v : Metric.sphere (0 : E) 1 :=
      ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (unitOfNeZero_norm hz_ne)⟩
    have hv_om : v ∈ Convex.omegaCone C :=
      interior_maximal
        (by rintro _ ⟨q, hq, rfl⟩
            exact C.smul_mem (interior_subset hq) (inv_pos.mpr hz_norm_pos).le)
        ((Homeomorph.smulOfNeZero ‖z‖⁻¹ (inv_ne_zero hz_norm_pos.ne')).isOpenMap _ isOpen_interior)
        ⟨z, hz_intC, rfl⟩
    have hz_memK : ‖z‖ • v.1 ∈ K := by
      change ‖z‖ • (‖z‖⁻¹ • z) ∈ K
      rw [smul_smul, mul_inv_cancel₀ hz_norm_pos.ne', one_smul]
      exact interior_subset hz
    have hrad_le : Convex.pseudoRadialFun K v.1 ≤ ‖z‖ :=
      (Convex.smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone
        (Convex.interior_cone_subset_radialConeDomain hK hv_om) hz_norm_pos).mp hz_memK
    refine ⟨v, hv_om, ‖z‖, hrad_le, ?_⟩
    change z = ‖z‖ • (‖z‖⁻¹ • z)
    rw [smul_smul, mul_inv_cancel₀ hz_norm_pos.ne', one_smul]
  refine hK.isClosed.closure_eq ▸ isClosed_closure.mem_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hpos
  have hinv_lt1 : ((n : ℝ) + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hz_int : (1 - ((n : ℝ) + 1)⁻¹) • y + ((n : ℝ) + 1)⁻¹ • p ∈ interior K :=
    hK.convex.combo_self_interior_mem_interior hy hp (sub_pos.mpr hinv_lt1).le hinv_pos
      (sub_add_cancel 1 _)
  have hmemS : (1 - ((n : ℝ) + 1)⁻¹) • y + ((n : ℝ) + 1)⁻¹ • p ∈ S := hS_int hz_int
  rcases hmemS with ⟨v, hv, r, hr, hvec⟩
  refine subset_closure (subset_convexHull ℝ _ ⟨v, hv, r, ?_, hvec⟩)
  rwa [hK.isClosed.closure_eq]

/-- Property `(M5)` (unsigned support function of convexification): for any function `f` bounded
away from zero on `Convex.omegaCone C` and `u ∈ closure (Convex.omegaDualCone C)`,
`absPseudoSupportFun (convexify C f) u.1 = ⨅ v : Convex.omegaCone C, |⟪v.1.1, u.1⟫| * f v.1`. -/
theorem absPseudoSupportFun_convexify [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (Convex.omegaDualCone C)) :
    Convex.absPseudoSupportFun (convexify C f) u.1 =
      ⨅ v : Convex.omegaCone C, |⟪v.1.1, u.1⟫| * f v.1 := by
  obtain ⟨c, hc_pos, hc_le⟩ := hf_bdd
  have hK := isCPseudoCone_convexify hsal hint ⟨c, hc_pos, hc_le⟩
  have huP : u.1 ∈ Convex.polarCone C := sphere_mem_polarCone hu
  have hf_pos : ∀ v ∈ Convex.omegaCone C, 0 < f v := fun v hv ↦ lt_of_lt_of_le hc_pos (hc_le v hv)
  have hbdd_below : BddBelow (Set.range fun v : Convex.omegaCone C ↦
      |⟪v.1.1, u.1⟫| * Convex.pseudoRadialFun (convexify C f) v.1.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact mul_nonneg (abs_nonneg _) (Convex.pseudoRadialFun_nonneg (convexify C f) v.1.1)
  have hbdd_below_f : BddBelow (Set.range fun v : Convex.omegaCone C ↦ |⟪v.1.1, u.1⟫| * f v.1) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact mul_nonneg (abs_nonneg _) (hf_pos v.1 v.2).le⟩
  refine le_antisymm ?_ ?_
  · rw [absPseudoSupportFun_eq_iInf_omegaCone hK hint hu]
    refine ciInf_mono hbdd_below fun v ↦ ?_
    exact mul_le_mul_of_nonneg_left (pseudoRadialFun_convexify_le hsal hint ⟨c, hc_pos, hc_le⟩ v.2)
      (abs_nonneg _)
  · set m : ℝ := ⨅ w : Convex.omegaCone C, |⟪w.1.1, u.1⟫| * f w.1
    have hsup_le : Convex.pseudoSupportFun (convexify C f) u.1 ≤ -m := by
      rw [Convex.pseudoSupportFun_le_iff hK.nonempty hK.subset huP]
      let S : Set E := {y : E | ∃ w ∈ Convex.omegaCone C, ∃ r : ℝ, f w ≤ r ∧ y = r • w.1}
      have hS_le : ∀ y ∈ S, ⟪u.1, y⟫ ≤ -m := by
        rintro _ ⟨w, hw, r, hr, rfl⟩
        have hnonpos : ⟪w.1, u.1⟫ ≤ 0 := by
          rw [real_inner_comm]
          exact Convex.mem_polarCone.mp huP w.1 (interior_subset hw)
        have hle_m : m ≤ |⟪w.1, u.1⟫| * f w := ciInf_le hbdd_below_f ⟨w, hw⟩
        have habs : |⟪w.1, u.1⟫| = -⟪w.1, u.1⟫ := abs_of_nonpos hnonpos
        rw [habs] at hle_m
        have hrm : m ≤ (-⟪w.1, u.1⟫) * r := hle_m.trans <|
          mul_le_mul_of_nonneg_left hr (neg_nonneg.mpr hnonpos)
        rw [real_inner_smul_right, real_inner_comm w.1 u.1] at *
        linarith
      have hconv_le : convexHull ℝ S ⊆ {y : E | ⟪u.1, y⟫ ≤ -m} :=
        convexHull_min hS_le (fun x hx y hy a b ha hb hab ↦ by
          change ⟪u.1, a • x + b • y⟫ ≤ -m
          have hx' : ⟪u.1, x⟫ ≤ -m := hx
          have hy' : ⟪u.1, y⟫ ≤ -m := hy
          have hax : a * ⟪u.1, x⟫ ≤ a * (-m) := mul_le_mul_of_nonneg_left hx' ha
          have hby : b * ⟪u.1, y⟫ ≤ b * (-m) := mul_le_mul_of_nonneg_left hy' hb
          have hlin : a * (-m) + b * (-m) = -m := by rw [← add_mul, hab, one_mul]
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          linarith)
      exact closure_minimal hconv_le
        (isClosed_le (continuous_const.inner continuous_id) continuous_const)
    have hneg_le := neg_le_neg hsup_le
    rwa [neg_neg, ← Convex.absPseudoSupportFun_def] at hneg_le

/-- **Pseudo-conjugate `(M6)`**: for a function `f` on `S_E`, its pseudo-conjugate with respect
to `C` at a unit vector `u` is
$f^*(u) = \bigl(\inf_{v \in \Omega_C} |\langle v, u \rangle|\, f(v)\bigr)^{-1}$. -/
noncomputable def pseudoConjugate (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) (u : Metric.sphere (0 : E) 1) : ℝ :=
  (⨅ v : Convex.omegaCone C, |⟪v.1.1, u.1⟫| * f v.1)⁻¹

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `pseudoConjugate`. -/
theorem pseudoConjugate_def (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) (u : Metric.sphere (0 : E) 1) :
    pseudoConjugate C f u =
      (⨅ v : Convex.omegaCone C, |⟪v.1.1, u.1⟫| * f v.1)⁻¹ := rfl

/-- When `f` is bounded away from zero on `Convex.omegaCone C` in a nontrivial space with
`interior C` nonempty, `pseudoConjugate C f` is bounded away from zero on
`Convex.omegaCone (Convex.polarCone C)`. -/
theorem isBoundedAwayFromZero_pseudoConjugate [Nontrivial E] {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f) :
    IsBoundedAwayFromZero (Convex.polarCone C) (pseudoConjugate C f) := by
  obtain ⟨c, hc_pos, hc_le⟩ := hf_bdd
  have hf_pos : ∀ v ∈ Convex.omegaCone C, 0 < f v := fun v hv ↦ lt_of_lt_of_le hc_pos (hc_le v hv)
  obtain ⟨p, hp⟩ := hint
  have hv₀_ex : (Convex.omegaCone C).Nonempty := by
    by_cases hp0 : p = 0
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds (hp0 ▸ hp))
      obtain ⟨e, he⟩ := exists_ne (0 : E)
      let v₀ : Metric.sphere (0 : E) 1 :=
        ⟨‖e‖⁻¹ • e, mem_sphere_zero_iff_norm.mpr (unitOfNeZero_norm he)⟩
      have hv₀_om : v₀ ∈ Convex.omegaCone C := by
        have hball_pt : (r / 2) • v₀.1 ∈ Metric.ball (0 : E) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere v₀, mul_one]
          exact half_lt_self hr
        have hmem_int : (r / 2) • v₀.1 ∈ interior (C : Set E) := hball hball_pt
        exact interior_maximal
          (by rintro _ ⟨q, hq, rfl⟩
              exact C.smul_mem (interior_subset hq) (inv_pos.mpr (half_pos hr)).le)
          ((Homeomorph.smulOfNeZero (r / 2)⁻¹ (inv_ne_zero (half_pos hr).ne')).isOpenMap _
            isOpen_interior)
          ⟨(r / 2) • v₀.1, hmem_int, by
            change (r / 2)⁻¹ • ((r / 2) • v₀.1) = v₀.1
            rw [inv_smul_smul₀ (half_pos hr).ne']⟩
      exact ⟨v₀, hv₀_om⟩
    · have hp_norm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      let v₀ : Metric.sphere (0 : E) 1 :=
        ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr (unitOfNeZero_norm hp0)⟩
      have hv₀_om : v₀ ∈ Convex.omegaCone C :=
        interior_maximal
          (by rintro _ ⟨q, hq, rfl⟩
              exact C.smul_mem (interior_subset hq) (inv_pos.mpr hp_norm_pos).le)
          ((Homeomorph.smulOfNeZero ‖p‖⁻¹ (inv_ne_zero hp_norm_pos.ne')).isOpenMap _
            isOpen_interior)
          ⟨p, hp, rfl⟩
      exact ⟨v₀, hv₀_om⟩
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  have : Nonempty (Convex.omegaCone C) := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨(f v₀)⁻¹, inv_pos.mpr (hf_pos v₀ hv₀), fun u hu ↦ ?_⟩
  have hbdd_below : BddBelow (Set.range fun v : Convex.omegaCone C ↦ |⟪v.1.1, u.1⟫| * f v.1) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact mul_nonneg (abs_nonneg _) (hf_pos v.1 v.2).le⟩
  have hle_v₀ : ⨅ v : Convex.omegaCone C, |⟪v.1.1, u.1⟫| * f v.1 ≤ f v₀ := by
    refine (ciInf_le hbdd_below ⟨v₀, hv₀⟩).trans ?_
    have hcs : |⟪v₀.1, u.1⟫| ≤ 1 := by
      have h1 := abs_real_inner_le_norm v₀.1 u.1
      rwa [norm_eq_of_mem_sphere v₀, norm_eq_of_mem_sphere u, mul_one] at h1
    exact mul_le_of_le_one_left (hf_pos v₀ hv₀).le hcs
  have hpos_iInf : 0 < ⨅ v : Convex.omegaCone C, |⟪v.1.1, u.1⟫| * f v.1 := by
    have hu_om : u ∈ Convex.omegaDualCone C := by
      rwa [Convex.omegaDualCone_eq_omegaCone_polarCone]
    obtain ⟨a, ha, ha_bound⟩ := exists_pos_mul_norm_le_neg_inner_of_mem_omegaDualCone hu_om
    refine lt_of_lt_of_le (mul_pos ha hc_pos) (le_ciInf fun v ↦ ?_)
    have h1 := ha_bound v.1.1 (interior_subset v.2)
    rw [norm_eq_of_mem_sphere v.1, mul_one] at h1
    have habs : a ≤ |⟪v.1.1, u.1⟫| := by
      have hneg : ⟪v.1.1, u.1⟫ ≤ -a := by linarith
      rw [abs_of_nonpos (hneg.trans (neg_nonpos.mpr ha.le))]
      linarith
    exact mul_le_mul habs (hc_le v.1 v.2) hc_pos.le (abs_nonneg _)
  rw [pseudoConjugate_def]
  exact inv_anti₀ hpos_iInf hle_v₀

/-- **Formula `(M6)`**: `pseudoConjugate C f` on `Convex.omegaDualCone C` is the radial
function of the copolar of `convexify C f`. -/
theorem pseudoConjugate_eq_pseudoRadialFun_copolar_convexify [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ Convex.omegaDualCone C) :
    pseudoConjugate C f u =
      Convex.pseudoRadialFun (Convex.copolar (convexify C f)) u.1 := by
  have hK := isCPseudoCone_convexify hsal hint hf_bdd
  have hsup := absPseudoSupportFun_convexify hsal hint hf_bdd (subset_closure hu)
  have hrec := absPseudoSupportFun_eq_inv_pseudoRadialFun_copolar hsal hK hu
  rw [pseudoConjugate_def, ← hsup, hrec, inv_inv]

/-- **Formula `(M6)` for a pseudo-cone**: the pseudo-conjugate of `pseudoRadialFun K` equals
`pseudoRadialFun (copolar K)` (and `(absPseudoSupportFun K)⁻¹`) on `Convex.omegaDualCone C`. -/
theorem pseudoConjugate_pseudoRadialFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : Convex.IsCPseudoCone C K)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ Convex.omegaDualCone C) :
    pseudoConjugate C (fun v ↦ Convex.pseudoRadialFun K v.1) u =
      Convex.pseudoRadialFun (Convex.copolar K) u.1 := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  rw [pseudoConjugate_eq_pseudoRadialFun_copolar_convexify hsal hint
    (isBoundedAwayFromZero_pseudoRadialFun hK) hu, convexify_pseudoRadialFun hint hK]

private lemma pseudoConjugate_double_of_pseudoRadialFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : Convex.IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ}
    (hg : ∀ u ∈ Convex.omegaCone (Convex.polarCone C),
      g u = Convex.pseudoRadialFun (Convex.copolar K) u.1)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ Convex.omegaCone C) :
    pseudoConjugate (Convex.polarCone C) g v = Convex.pseudoRadialFun K v.1 := by
  have hsal_star : ((Convex.polarCone C : PointedCone ℝ E) : ConvexCone ℝ E).Salient :=
    Convex.salient_polarCone_of_interior_nonempty hint
  have hint_star : (interior (Convex.polarCone C : Set E)).Nonempty :=
    Convex.interior_polarCone_nonempty_of_salient hsal
  have hv_om : v ∈ Convex.omegaDualCone (Convex.polarCone C) := by
    rw [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone]
    exact hv
  have hcongr : (fun u : Convex.omegaCone (Convex.polarCone C) ↦ |⟪u.1.1, v.1⟫| * g u.1) =
      (fun u : Convex.omegaCone (Convex.polarCone C) ↦
        |⟪u.1.1, v.1⟫| * Convex.pseudoRadialFun (Convex.copolar K) u.1.1) := by
    ext u; rw [hg u.1 u.2]
  rw [pseudoConjugate_def, hcongr]
  have h2 := pseudoConjugate_pseudoRadialFun hsal_star hint_star
    (Convex.isCPseudoCone_copolar hsal hK) hv_om
  rwa [Convex.copolar_copolar hsal hK] at h2

/-- **Double pseudo-conjugate `(M6a)`**: `(pseudoConjugate C f)^*` with respect to `polarCone C`
equals the radial function of `convexify C f` on `Convex.omegaCone C`. -/
theorem pseudoConjugate_pseudoConjugate_eq_pseudoRadialFun_convexify [Nontrivial E]
    {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ Convex.omegaCone C) :
    pseudoConjugate (Convex.polarCone C) (pseudoConjugate C f) v =
      Convex.pseudoRadialFun (convexify C f) v.1 := by
  refine pseudoConjugate_double_of_pseudoRadialFun hsal hint
    (isCPseudoCone_convexify hsal hint hf_bdd) (fun u hu ↦ ?_) hv
  rw [← Convex.omegaDualCone_eq_omegaCone_polarCone] at hu
  exact pseudoConjugate_eq_pseudoRadialFun_copolar_convexify hsal hint hf_bdd hu

/-- **Double pseudo-conjugate inequality `(M6a)`**: `(f^*)^*(v) ≤ f(v)` on `Convex.omegaCone C`. -/
theorem pseudoConjugate_pseudoConjugate_le [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ Convex.omegaCone C) :
    pseudoConjugate (Convex.polarCone C) (pseudoConjugate C f) v ≤ f v := by
  rw [pseudoConjugate_pseudoConjugate_eq_pseudoRadialFun_convexify hsal hint hf_bdd hv]
  exact pseudoRadialFun_convexify_le hsal hint hf_bdd hv

/-- **Double pseudo-conjugate fixed-point criterion `(M6a)`**: `(f^*)^* = f` on `Convex.omegaCone C`
if and only if `f` agrees on `Convex.omegaCone C` with the radial function of some $C$-pseudo-cone
(equivalently `convexify C f`). -/
theorem pseudoConjugate_pseudoConjugate_eq_iff [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f) :
    (∀ v ∈ Convex.omegaCone C,
      pseudoConjugate (Convex.polarCone C) (pseudoConjugate C f) v = f v) ↔
    ∃ K : Set E, Convex.IsCPseudoCone C K ∧
      ∀ v ∈ Convex.omegaCone C, f v = Convex.pseudoRadialFun K v.1 := by
  constructor
  · intro heq
    refine ⟨convexify C f, isCPseudoCone_convexify hsal hint hf_bdd, fun v hv ↦ ?_⟩
    rw [← pseudoConjugate_pseudoConjugate_eq_pseudoRadialFun_convexify hsal hint hf_bdd hv]
    exact (heq v hv).symm
  · rintro ⟨K, hK, heq⟩ v hv
    rw [heq v hv]
    refine pseudoConjugate_double_of_pseudoRadialFun hsal hint hK (fun u hu ↦ ?_) hv
    have hu_om : u ∈ Convex.omegaDualCone C := by
      rwa [Convex.omegaDualCone_eq_omegaCone_polarCone]
    have hcongr2 : pseudoConjugate C f u =
        pseudoConjugate C (fun w ↦ Convex.pseudoRadialFun K w.1) u := by
      rw [pseudoConjugate_def, pseudoConjugate_def]
      congr 1; congr 1; ext w; rw [heq w.1 w.2]
    rw [hcongr2, pseudoConjugate_pseudoRadialFun hsal hint hK hu_om]

/-- **Triple pseudo-conjugate identity `(M7)`**: `((f^*)^*)^* = f^*` on `Convex.omegaDualCone C`. -/
theorem pseudoConjugate_three [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ Convex.omegaDualCone C) :
    pseudoConjugate C (pseudoConjugate (Convex.polarCone C) (pseudoConjugate C f)) u =
      pseudoConjugate C f u := by
  have hcongr : (fun v : Convex.omegaCone C ↦
      |⟪v.1.1, u.1⟫| * pseudoConjugate (Convex.polarCone C) (pseudoConjugate C f) v.1) =
      (fun v : Convex.omegaCone C ↦
        |⟪v.1.1, u.1⟫| * Convex.pseudoRadialFun (convexify C f) v.1.1) := by
    ext v
    rw [pseudoConjugate_pseudoConjugate_eq_pseudoRadialFun_convexify hsal hint hf_bdd v.2]
  rw [pseudoConjugate_def, hcongr]
  have hK := isCPseudoCone_convexify hsal hint hf_bdd
  rw [show (⨅ v : Convex.omegaCone C,
      |⟪v.1.1, u.1⟫| * Convex.pseudoRadialFun (convexify C f) v.1.1)⁻¹ =
      pseudoConjugate C (fun v ↦ Convex.pseudoRadialFun (convexify C f) v.1) u from rfl]
  rw [pseudoConjugate_pseudoRadialFun hsal hint hK hu,
    pseudoConjugate_eq_pseudoRadialFun_copolar_convexify hsal hint hf_bdd hu]

/-- **Dual triple pseudo-conjugate identity `(M7)`**: `((f^*)^*)^* = f^*` stated for functions
`f` on the dual sphere via `Convex.polarCone C`. -/
theorem pseudoConjugate_three_dual [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero (Convex.polarCone C) f)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ Convex.omegaCone C) :
    pseudoConjugate (Convex.polarCone C)
        (pseudoConjugate C (pseudoConjugate (Convex.polarCone C) f)) v =
      pseudoConjugate (Convex.polarCone C) f v := by
  have h := pseudoConjugate_three (Convex.salient_polarCone_of_interior_nonempty hint)
    (Convex.interior_polarCone_nonempty_of_salient hsal) hf_bdd
    (by rw [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone]; exact hv)
  rwa [Convex.polarCone_polarCone] at h

end ConvexificationAndConjugate

/-! ### Section 3: Pseudo-subdifferential, copolar normal symmetry, and Lemma 2.1 -/

section PseudoSubdifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pseudo-subdifferential `(M8)`**:
$\partial^\bullet K = \{(v, u) \in \Omega_C \times \Omega_{C^\circ} \mid
u \in N_K(\varrho_K(v) v)\}$. -/
def pseudoSubdiff (C : ProperCone ℝ E) (K : Set E) :
    Set (Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1) :=
  {p | p.1 ∈ Convex.omegaCone C ∧ p.2 ∈ Convex.omegaDualCone C ∧
    Convex.IsPseudoOuterNormal K (Convex.pseudoRadialMap K p.1) p.2.1}

/-- Definitional unfolding of `pseudoSubdiff`. -/
theorem pseudoSubdiff_def (C : ProperCone ℝ E) (K : Set E) :
    pseudoSubdiff C K =
      {p | p.1 ∈ Convex.omegaCone C ∧ p.2 ∈ Convex.omegaDualCone C ∧
        Convex.IsPseudoOuterNormal K (Convex.pseudoRadialMap K p.1) p.2.1} := rfl

@[simp, grind =]
theorem mem_pseudoSubdiff {C : ProperCone ℝ E} {K : Set E}
    {p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1} :
    p ∈ pseudoSubdiff C K ↔
      p.1 ∈ Convex.omegaCone C ∧ p.2 ∈ Convex.omegaDualCone C ∧
        Convex.IsPseudoOuterNormal K (Convex.pseudoRadialMap K p.1) p.2.1 := Iff.rfl

/-- **Reverse pseudo-subdifferential `(M9)`**: $\partial^\circ K = \{(u, v) \mid (v, u) \in
\partial^\bullet K\}$. -/
def revPseudoSubdiff (C : ProperCone ℝ E) (K : Set E) :
    Set (Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1) :=
  Prod.swap ⁻¹' pseudoSubdiff C K

/-- Definitional unfolding of `revPseudoSubdiff`. -/
theorem revPseudoSubdiff_def (C : ProperCone ℝ E) (K : Set E) :
    revPseudoSubdiff C K = Prod.swap ⁻¹' pseudoSubdiff C K := rfl

@[simp, grind =]
theorem mem_revPseudoSubdiff {C : ProperCone ℝ E} {K : Set E}
    {p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1} :
    p ∈ revPseudoSubdiff C K ↔ (p.2, p.1) ∈ pseudoSubdiff C K := Iff.rfl

/-- `pseudoSubdiff C K` is a Borel measurable subset of `S_E × S_E`. -/
theorem measurableSet_pseudoSubdiff [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    MeasurableSet (pseudoSubdiff C K) := by
  have heq : pseudoSubdiff C K =
      (Convex.omegaCone C ×ˢ Convex.omegaDualCone C) ∩
        {p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 |
          p.1 ∈ Convex.omegaCone C ∧ p.2 ∈ Convex.omegaDualCone C ∧
          ⟪Convex.pseudoRadialMap K p.1, p.2.1⟫ = Convex.pseudoSupportFun K p.2.1} := by
    ext ⟨v, u⟩
    simp only [mem_pseudoSubdiff, mem_inter_iff, mem_prod, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hu, hnor⟩
      exact ⟨⟨hv, hu⟩, hv, hu, hnor.eq_pseudoSupportFun hK⟩
    · rintro ⟨_, hv, hu, heq_sup⟩
      refine ⟨hv, hu, ?_⟩
      have hmem_fr := Convex.pseudoRadialMap_mem_frontier hK.isPseudoCone
        (Convex.omegaCone_subset_omegaConeSet hK hv)
      refine ⟨hmem_fr, norm_eq_of_mem_sphere u, fun z hz ↦ ?_⟩
      rw [inner_sub_left, sub_nonpos]
      have hle := Convex.inner_le_pseudoSupportFun hK.subset (interior_subset hu) hz
      have hcomm : ⟪(u : E), z⟫ = ⟪z, (u : E)⟫ := real_inner_comm _ _
      linarith
  rw [heq]
  have hrel_closed : IsClosed
      ((Subtype.val : (Convex.omegaCone C ×ˢ Convex.omegaDualCone C :
        Set (Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1)) →
        Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1) ⁻¹'
      {p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 |
        p.1 ∈ Convex.omegaCone C ∧ p.2 ∈ Convex.omegaDualCone C ∧
        ⟪Convex.pseudoRadialMap K p.1, p.2.1⟫ = Convex.pseudoSupportFun K p.2.1}) := by
    rw [← isSeqClosed_iff_isClosed]
    intro pseq p₀ hmem htend
    have hrad_cont : ContinuousOn (Convex.pseudoRadialMap K) (Convex.omegaCone C) :=
      (Convex.continuousOn_pseudoRadialMap hK).mono Set.Subset.rfl
    have hsup_cont : ContinuousOn (Convex.pseudoSupportFun K)
        (interior (Convex.polarCone C : Set E)) :=
      Convex.continuousOn_pseudoSupportFun hK.nonempty hK.subset
    have hp1_tend : Tendsto (fun n ↦ (pseq n).1.1) atTop (𝓝 p₀.1.1) :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp htend
    have hp2_tend : Tendsto (fun n ↦ (pseq n).1.2) atTop (𝓝 p₀.1.2) :=
      (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp htend
    have hrad_tend : Tendsto (fun n ↦ Convex.pseudoRadialMap K (pseq n).1.1) atTop
        (𝓝 (Convex.pseudoRadialMap K p₀.1.1)) :=
      (hrad_cont.continuousWithinAt p₀.2.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp1_tend
          (Eventually.of_forall fun n ↦ (pseq n).2.1))
    have hu_tend : Tendsto (fun n ↦ ((pseq n).1.2 : E)) atTop (𝓝 (p₀.1.2 : E)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hp2_tend
    have hsup_tend : Tendsto (fun n ↦ Convex.pseudoSupportFun K ((pseq n).1.2 : E)) atTop
        (𝓝 (Convex.pseudoSupportFun K (p₀.1.2 : E))) :=
      (hsup_cont.continuousWithinAt p₀.2.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Eventually.of_forall fun n ↦ (pseq n).2.2))
    refine ⟨p₀.2.1, p₀.2.2, ?_⟩
    exact tendsto_nhds_unique (hrad_tend.inner hu_tend)
      (hsup_tend.congr' (Eventually.of_forall fun n ↦ (hmem n).2.2.symm))
  obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hrel_closed
  have hinter : (Convex.omegaCone C ×ˢ Convex.omegaDualCone C) ∩
      {p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 |
        p.1 ∈ Convex.omegaCone C ∧ p.2 ∈ Convex.omegaDualCone C ∧
        ⟪Convex.pseudoRadialMap K p.1, p.2.1⟫ = Convex.pseudoSupportFun K p.2.1} =
      (Convex.omegaCone C ×ˢ Convex.omegaDualCone C) ∩ F := by
    ext p
    constructor
    · rintro ⟨hp_prod, hp_pred⟩
      refine ⟨hp_prod, ?_⟩
      have h1 : (⟨p, hp_prod⟩ : (Convex.omegaCone C ×ˢ Convex.omegaDualCone C :
          Set (Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1))) ∈ Subtype.val ⁻¹' F := by
        rw [hF_eq]; exact hp_pred
      exact h1
    · rintro ⟨hp_prod, hpF⟩
      refine ⟨hp_prod, ?_⟩
      have h1 : (⟨p, hp_prod⟩ : (Convex.omegaCone C ×ˢ Convex.omegaDualCone C :
          Set (Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1))) ∈ Subtype.val ⁻¹' F := hpF
      rwa [hF_eq] at h1
  rw [hinter]
  exact ((Convex.isOpen_omegaCone C).prod (Convex.isOpen_omegaDualCone C)).measurableSet.inter
    hF_closed.measurableSet

/-- `revPseudoSubdiff C K` is a Borel measurable subset of `S_E × S_E`. -/
theorem measurableSet_revPseudoSubdiff [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    MeasurableSet (revPseudoSubdiff C K) :=
  (measurableSet_pseudoSubdiff hK).preimage measurable_swap

/-- **Copolar symmetry of pseudo-subdifferentials**: `(u, v) ∈ pseudoSubdiff (polarCone C)
(copolar K)` if and only if `(u, v) ∈ revPseudoSubdiff C K` (i.e. `(v, u) ∈ pseudoSubdiff C K`).
-/
theorem mem_pseudoSubdiff_copolar_iff {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : Convex.IsCPseudoCone C K)
    {u v : Metric.sphere (0 : E) 1} :
    (u, v) ∈ pseudoSubdiff (Convex.polarCone C) (Convex.copolar K) ↔
      (u, v) ∈ revPseudoSubdiff C K := by
  have hKstar := Convex.isCPseudoCone_copolar hsal hK
  have hv_iff : v ∈ Convex.omegaDualCone (Convex.polarCone C) ↔ v ∈ Convex.omegaCone C := by
    rw [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone]
  have hu_iff : u ∈ Convex.omegaCone (Convex.polarCone C) ↔ u ∈ Convex.omegaDualCone C := by
    rw [Convex.omegaDualCone_eq_omegaCone_polarCone]
  rw [mem_pseudoSubdiff, mem_revPseudoSubdiff, mem_pseudoSubdiff, hv_iff, hu_iff]
  refine ⟨fun ⟨hu, hv, hnor⟩ ↦ ⟨hv, hu, ?_⟩, fun ⟨hv, hu, hnor⟩ ↦ ⟨hu, hv, ?_⟩⟩
  · have hv_om : v ∈ Convex.omegaDualCone (Convex.polarCone C) := by
      rwa [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone]
    have heq := hnor.eq_pseudoSupportFun hKstar
    have hsup_eq : Convex.pseudoSupportFun (Convex.copolar K) v.1 =
        -(Convex.absPseudoSupportFun (Convex.copolar K) v.1) := by
      rw [Convex.absPseudoSupportFun_def, neg_neg]
    have hKstar_rad_eq := absPseudoSupportFun_eq_inv_pseudoRadialFun_copolar hsal hK hu
    have hK_sup_eq := pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar hsal hint hK hv
    have heq_inv : (Convex.absPseudoSupportFun K u.1)⁻¹ * ⟪u.1, v.1⟫ =
        -(Convex.pseudoRadialFun K v.1)⁻¹ := by
      have h1 : ⟪Convex.pseudoRadialMap (Convex.copolar K) u, v.1⟫ =
          Convex.pseudoSupportFun (Convex.copolar K) v.1 := heq
      rw [Convex.pseudoRadialMap_def, real_inner_smul_left, hsup_eq] at h1
      have hrad_inv : Convex.pseudoRadialFun (Convex.copolar K) u.1 =
          (Convex.absPseudoSupportFun K u.1)⁻¹ := by
        rw [hKstar_rad_eq, inv_inv]
      have hsup_inv : Convex.absPseudoSupportFun (Convex.copolar K) v.1 =
          (Convex.pseudoRadialFun K v.1)⁻¹ := by
        rw [hK_sup_eq, inv_inv]
      rw [hrad_inv, hsup_inv] at h1
      exact h1
    have hrad_pos : 0 < Convex.pseudoRadialFun K v.1 :=
      (Convex.exists_smul_eq_pseudoRadialFun hK.isPseudoCone
        (Convex.interior_cone_subset_radialConeDomain hK hv)).1
    have hsup_pos : 0 < Convex.absPseudoSupportFun K u.1 := Convex.absPseudoSupportFun_pos hK hu
    have hmul_eq : Convex.pseudoRadialFun K v.1 * ⟪v.1, u.1⟫ =
        Convex.pseudoSupportFun K u.1 := by
      field_simp [hrad_pos.ne', hsup_pos.ne'] at heq_inv
      rw [Convex.absPseudoSupportFun_def, neg_neg] at heq_inv
      have hcomm : ⟪(u : E), (v : E)⟫ = ⟪(v : E), (u : E)⟫ := real_inner_comm _ _
      rw [← hcomm, mul_comm]
      exact heq_inv
    have hmem_fr := Convex.pseudoRadialMap_mem_frontier hK.isPseudoCone
      (Convex.omegaCone_subset_omegaConeSet hK hv)
    refine ⟨hmem_fr, norm_eq_of_mem_sphere u, fun z hz ↦ ?_⟩
    rw [inner_sub_left, sub_nonpos]
    change ⟪z, u.1⟫ ≤ ⟪Convex.pseudoRadialMap K v, u.1⟫
    rw [Convex.pseudoRadialMap_def, real_inner_smul_left, hmul_eq]
    have hle := Convex.inner_le_pseudoSupportFun hK.subset (interior_subset hu) hz
    have hcomm : ⟪(u : E), z⟫ = ⟪z, (u : E)⟫ := real_inner_comm _ _
    linarith
  · have hv_om : v ∈ Convex.omegaDualCone (Convex.polarCone C) := by
      rwa [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone]
    have heq := hnor.eq_pseudoSupportFun hK
    have hsup_eq : Convex.pseudoSupportFun K u.1 = -(Convex.absPseudoSupportFun K u.1) := by
      rw [Convex.absPseudoSupportFun_def, neg_neg]
    have hKstar_rad_eq := absPseudoSupportFun_eq_inv_pseudoRadialFun_copolar hsal hK hu
    have hK_sup_eq := pseudoRadialFun_eq_inv_absPseudoSupportFun_copolar hsal hint hK hv
    have heq_inv : (Convex.absPseudoSupportFun (Convex.copolar K) v.1)⁻¹ * ⟪v.1, u.1⟫ =
        -(Convex.pseudoRadialFun (Convex.copolar K) u.1)⁻¹ := by
      have h1 : ⟪Convex.pseudoRadialMap K v, u.1⟫ = Convex.pseudoSupportFun K u.1 := heq
      rw [Convex.pseudoRadialMap_def, real_inner_smul_left, hsup_eq, hKstar_rad_eq,
        hK_sup_eq] at h1
      exact h1
    have hK_rad_pos : 0 < Convex.pseudoRadialFun (Convex.copolar K) u.1 :=
      (Convex.exists_smul_eq_pseudoRadialFun hKstar.isPseudoCone
        (Convex.interior_cone_subset_radialConeDomain hKstar hu)).1
    have hsup_pos : 0 < Convex.absPseudoSupportFun (Convex.copolar K) v.1 :=
      Convex.absPseudoSupportFun_pos hKstar hv_om
    have hmul_eq : Convex.pseudoRadialFun (Convex.copolar K) u.1 * ⟪u.1, v.1⟫ =
        Convex.pseudoSupportFun (Convex.copolar K) v.1 := by
      field_simp [hK_rad_pos.ne', hsup_pos.ne'] at heq_inv
      rw [Convex.absPseudoSupportFun_def, neg_neg] at heq_inv
      have hcomm : ⟪(v : E), (u : E)⟫ = ⟪(u : E), (v : E)⟫ := real_inner_comm _ _
      rw [← hcomm, mul_comm]
      exact heq_inv
    have hmem_fr := Convex.pseudoRadialMap_mem_frontier hKstar.isPseudoCone
      (Convex.omegaCone_subset_omegaConeSet hKstar hu)
    refine ⟨hmem_fr, norm_eq_of_mem_sphere v, fun z hz ↦ ?_⟩
    rw [inner_sub_left, sub_nonpos]
    change ⟪z, v.1⟫ ≤ ⟪Convex.pseudoRadialMap (Convex.copolar K) u, v.1⟫
    rw [Convex.pseudoRadialMap_def, real_inner_smul_left, hmul_eq]
    have hle := Convex.inner_le_pseudoSupportFun hKstar.subset (interior_subset hv_om) hz
    have hcomm : ⟪(v : E), z⟫ = ⟪z, (v : E)⟫ := real_inner_comm _ _
    linarith

/-- **Fenchel–Young inequality for the pseudo-conjugate**: for any positive function `f` bounded
away from zero on `Convex.omegaCone C` and any `(v, u) ∈ Convex.omegaCone C ×ˢ
Convex.omegaDualCone C`, $f(v)\, f^*(u) \ge |\langle v, u \rangle|^{-1}$. -/
theorem mul_pseudoConjugate_ge_inv_abs_inner {C : ProperCone ℝ E}
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f)
    {v u : Metric.sphere (0 : E) 1}
    (hv : v ∈ Convex.omegaCone C) (hu : u ∈ Convex.omegaDualCone C) :
    (|⟪v.1, u.1⟫|)⁻¹ ≤ f v * pseudoConjugate C f u := by
  have : Nonempty (Convex.omegaCone C) := ⟨⟨v, hv⟩⟩
  obtain ⟨c, hc_pos, hc_le⟩ := hf_bdd
  have hf_pos : ∀ w ∈ Convex.omegaCone C, 0 < f w := fun w hw ↦ lt_of_lt_of_le hc_pos (hc_le w hw)
  have hbdd_below : BddBelow (Set.range fun w : Convex.omegaCone C ↦ |⟪w.1.1, u.1⟫| * f w.1) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact mul_nonneg (abs_nonneg _) (hf_pos w.1 w.2).le⟩
  have hpos_iInf : 0 < ⨅ w : Convex.omegaCone C, |⟪w.1.1, u.1⟫| * f w.1 := by
    obtain ⟨a, ha, ha_bound⟩ := exists_pos_mul_norm_le_neg_inner_of_mem_omegaDualCone hu
    refine lt_of_lt_of_le (mul_pos ha hc_pos) (le_ciInf fun w ↦ ?_)
    have h1 := ha_bound w.1.1 (interior_subset w.2)
    rw [norm_eq_of_mem_sphere w.1, mul_one] at h1
    have hneg : ⟪w.1.1, u.1⟫ ≤ -a := by linarith
    have habs : a ≤ |⟪w.1.1, u.1⟫| := by
      rw [abs_of_nonpos (hneg.trans (neg_nonpos.mpr ha.le))]
      linarith
    exact mul_le_mul habs (hc_le w.1 w.2) hc_pos.le (abs_nonneg _)
  have hvu_neg : ⟪v.1, u.1⟫ < 0 := by
    have hv_ne : v.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere v; simp [h0] at h1
    rw [real_inner_comm]
    exact (Convex.interior_polarCone_iff C u.1).mp hu v.1 (interior_subset hv) hv_ne
  have habs_pos : 0 < |⟪v.1, u.1⟫| := abs_pos.mpr hvu_neg.ne
  have hle_prod : ⨅ w : Convex.omegaCone C, |⟪w.1.1, u.1⟫| * f w.1 ≤ |⟪v.1, u.1⟫| * f v :=
    ciInf_le hbdd_below ⟨v, hv⟩
  have hdiv : (|⟪v.1, u.1⟫| * f v)⁻¹ ≤ pseudoConjugate C f u := by
    rw [pseudoConjugate_def]
    exact inv_anti₀ hpos_iInf hle_prod
  calc (|⟪v.1, u.1⟫|)⁻¹ = f v * (|⟪v.1, u.1⟫| * f v)⁻¹ := by
        field_simp [(hf_pos v hv).ne', habs_pos.ne']
    _ ≤ f v * pseudoConjugate C f u := mul_le_mul_of_nonneg_left hdiv (hf_pos v hv).le

/-- **Fenchel–Young equality characterization for the pseudo-conjugate**: for any `f` bounded away
from zero on `Convex.omegaCone C` and `(v, u) ∈ Convex.omegaCone C ×ˢ Convex.omegaDualCone C`,
$f(v)\, f^*(u) = |\langle v, u \rangle|^{-1}$ if and only if
$(v, u) \in \partial^\bullet(\langle f \rangle)$ and
$f(v) = \varrho_{\langle f \rangle}(v)$. -/
theorem mul_pseudoConjugate_eq_inv_abs_inner_iff [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_bdd : IsBoundedAwayFromZero C f)
    {v u : Metric.sphere (0 : E) 1}
    (hv : v ∈ Convex.omegaCone C) (hu : u ∈ Convex.omegaDualCone C) :
    f v * pseudoConjugate C f u = (|⟪v.1, u.1⟫|)⁻¹ ↔
      (v, u) ∈ pseudoSubdiff C (convexify C f) ∧
        f v = Convex.pseudoRadialFun (convexify C f) v.1 := by
  obtain ⟨c, hc_pos, hc_le⟩ := hf_bdd
  have hf_pos : ∀ w ∈ Convex.omegaCone C, 0 < f w := fun w hw ↦ lt_of_lt_of_le hc_pos (hc_le w hw)
  have hK := isCPseudoCone_convexify hsal hint ⟨c, hc_pos, hc_le⟩
  have hconj : pseudoConjugate C f u = (Convex.absPseudoSupportFun (convexify C f) u.1)⁻¹ := by
    rw [pseudoConjugate_def,
      absPseudoSupportFun_convexify hsal hint ⟨c, hc_pos, hc_le⟩ (subset_closure hu)]
  have hrad_pos : 0 < Convex.pseudoRadialFun (convexify C f) v.1 :=
    (Convex.exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (Convex.interior_cone_subset_radialConeDomain hK hv)).1
  have hsup_pos : 0 < Convex.absPseudoSupportFun (convexify C f) u.1 :=
    Convex.absPseudoSupportFun_pos hK hu
  have hvu_neg : ⟪v.1, u.1⟫ < 0 := by
    have hv_ne : v.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere v; simp [h0] at h1
    rw [real_inner_comm]
    exact (Convex.interior_polarCone_iff C u.1).mp hu v.1 (interior_subset hv) hv_ne
  have habs_pos : 0 < |⟪v.1, u.1⟫| := abs_pos.mpr hvu_neg.ne
  have habs_eq : |⟪v.1, u.1⟫| = -⟪v.1, u.1⟫ := abs_of_neg hvu_neg
  have hmemK : Convex.pseudoRadialFun (convexify C f) v.1 • v.1 ∈ convexify C f :=
    (Convex.exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (Convex.interior_cone_subset_radialConeDomain hK hv)).2.1
  have hineq_K : Convex.absPseudoSupportFun (convexify C f) u.1 ≤
      |⟪v.1, u.1⟫| * Convex.pseudoRadialFun (convexify C f) v.1 := by
    have h1 := Convex.inner_le_pseudoSupportFun hK.subset (interior_subset hu) hmemK
    rw [real_inner_smul_right] at h1
    have hcomm : ⟪(u : E), (v : E)⟫ = ⟪(v : E), (u : E)⟫ := real_inner_comm _ _
    rw [hcomm, mul_comm] at h1
    have h2 : -Convex.pseudoSupportFun (convexify C f) u.1 ≤
        -⟪v.1, u.1⟫ * Convex.pseudoRadialFun (convexify C f) v.1 := by linarith
    rw [← Convex.absPseudoSupportFun_def, ← habs_eq] at h2
    exact h2
  have hrad_le := pseudoRadialFun_convexify_le hsal hint ⟨c, hc_pos, hc_le⟩ hv
  constructor
  · intro heq
    rw [hconj] at heq
    have hprod_eq : |⟪v.1, u.1⟫| * f v = Convex.absPseudoSupportFun (convexify C f) u.1 := by
      have h1 := congrArg Inv.inv heq
      rw [inv_inv] at h1
      have hne_f : f v ≠ 0 := (hf_pos v hv).ne'
      have hne_s : Convex.absPseudoSupportFun (convexify C f) u.1 ≠ 0 := hsup_pos.ne'
      field_simp [hne_f, hne_s, habs_pos.ne'] at h1
      linarith
    have hsup_eq : Convex.absPseudoSupportFun (convexify C f) u.1 =
        |⟪v.1, u.1⟫| * Convex.pseudoRadialFun (convexify C f) v.1 := by
      refine le_antisymm hineq_K ?_
      rw [← hprod_eq]
      exact mul_le_mul_of_nonneg_left hrad_le habs_pos.le
    have hrad_eq : f v = Convex.pseudoRadialFun (convexify C f) v.1 := by
      have h1 : |⟪v.1, u.1⟫| * f v = |⟪v.1, u.1⟫| * Convex.pseudoRadialFun (convexify C f) v.1 :=
        hprod_eq.trans hsup_eq
      exact mul_left_cancel₀ habs_pos.ne' h1
    refine ⟨⟨hv, hu, ?_⟩, hrad_eq⟩
    have hmem_fr := Convex.pseudoRadialMap_mem_frontier hK.isPseudoCone
      (Convex.omegaCone_subset_omegaConeSet hK hv)
    refine ⟨hmem_fr, norm_eq_of_mem_sphere u, fun z hz ↦ ?_⟩
    rw [inner_sub_left, sub_nonpos]
    change ⟪z, u.1⟫ ≤ ⟪Convex.pseudoRadialMap (convexify C f) v, u.1⟫
    rw [Convex.pseudoRadialMap_def, real_inner_smul_left]
    have hinner_pt : Convex.pseudoRadialFun (convexify C f) v.1 * ⟪v.1, u.1⟫ =
        Convex.pseudoSupportFun (convexify C f) u.1 := by
      rw [← neg_inj, ← Convex.absPseudoSupportFun_def, hsup_eq, habs_eq]
      ring
    rw [hinner_pt]
    have hle := Convex.inner_le_pseudoSupportFun hK.subset (interior_subset hu) hz
    have hcomm : ⟪(u : E), z⟫ = ⟪z, (u : E)⟫ := real_inner_comm _ _
    linarith
  · rintro ⟨⟨_, _, hnor⟩, hrad_eq⟩
    have heq_sup := hnor.eq_pseudoSupportFun hK
    rw [Convex.pseudoRadialMap_def, real_inner_smul_left, ← neg_inj,
      ← Convex.absPseudoSupportFun_def] at heq_sup
    have hprod : |⟪v.1, u.1⟫| * f v = Convex.absPseudoSupportFun (convexify C f) u.1 := by
      rw [hrad_eq, habs_eq]
      linarith
    rw [hconj, ← hprod]
    field_simp [habs_pos.ne', (hf_pos v hv).ne']

end PseudoSubdifferential

end Papers.arxiv_2503_10449
