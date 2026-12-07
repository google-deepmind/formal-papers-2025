module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2502_19381.PlanarVolumeTransfer

import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification of Planar Stationary Lines (Proposition 4)

Formalization under standard Lean axioms of the complete two-dimensional classification of
stationary lines and their extremality types from Mushkarov–Nikolov (`arXiv:2502.19381v2`,
Proposition 4):

For a planar cone $K \subseteq E$ spanned by two linearly independent vectors $e_0, e_1$ with
aperture $\alpha = \angle(e_0, e_1) \in (0, \pi)$ in a two-dimensional real inner product space:

1. **Non-acute regime ($\alpha \ge \pi/2$)**: the stationary point set is $S = \mathrm{int}(K)$,
   and every $A \in \mathrm{int}(K)$ admits a unique stationary line, which is the strict global
   minimizer of cross-section length on admissible lines through $A$.
2. **Acute regime ($\alpha < \pi/2$)**: with the enlarged closed sector
   $T = \mathrm{planarEnlargedCone}$ of half-angle
   $\theta(\alpha) = \arctan\bigl(((1+\sin^2(\alpha/2))/(1+\cos^2(\alpha/2)))^{3/2}\bigr)$,
   one has $S = T \setminus \{0\}$, and:
   - for $A \in K \setminus \{0\}$, there is a unique stationary line, which is the strict global
     minimizer;
   - for $A \in \mathrm{int}(T) \setminus K$, there are exactly two stationary lines: one strict
     local minimizer and one strict local maximizer;
   - for $A \in \partial T \setminus \{0\}$, there is a unique stationary line, which is a saddle
     (neither a local minimum nor a local maximum).

## Main declarations

* `prop_geom4_nonacute`: complete non-acute classification ($\alpha \ge \pi/2$).
* `stationaryPointSet_eq_planarEnlargedCone_sdiff_zero`: $S = T \setminus \{0\}$ for acute
  planar cones.
* `prop_geom4_acute_mem_cone`, `prop_geom4_acute_mem_interior_sdiff`,
  `prop_geom4_acute_mem_frontier`, `prop_geom4_acute`: complete acute classification
  ($\alpha < \pi/2$).
* `witness_planarCone_nonacute`, `witness_planarCone_acute`: concrete intended-domain witnesses
  in `EuclideanSpace ℝ (Fin 2)` realizing both regimes and all three acute subregions.

## Source correspondence

* Section 2, Proposition 4 (`\label{geom4}`, `cone.tex`, lines
  265–287, `arXiv:2502.19381v2`).
-/

public section

namespace Papers.arxiv_2502_19381

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Proposition 4: non-acute and acute planar classifications -/

section PlanarClassification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma mobius_param_of_isStationary [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2)
    {A b : E} (hstat : IsStationaryHyperplane (hyperangleCone e hli hdim) A b) :
    let α := InnerProductGeometry.angle (e 0) (e 1)
    let r := planarRatioCoord e b
    0 < r ∧ b = planarAdmissibleVec e hli A r ∧
      planarMobiusRatio α ((r - 1) / (r + 1)) =
        ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫ := by
  obtain ⟨hr, _, hbeq⟩ := eq_planarAdmissibleVec_of_mem_admissibleVectors e hli hdim
    ⟨hstat.1, hstat.2.1⟩
  have hrat := ((isStationaryHyperplane_finrank_two_iff_planarRatioFn e hli hdim).mp hstat).2.2.1
  rw [← planarRatioCoord_def e b] at hr hbeq hrat
  have hc := (cos_half_angle_pos e hli).ne'
  have hs := sin_half_angle_pos e hli
  exact ⟨hr, hbeq, by rw [← planarRatioFn_eq_mobius_of_pos hc hs hr]; exact hrat.symm⟩

omit [FiniteDimensional ℝ E] in
private lemma ratio_lt_of_mobius (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    {A : E} (hX : 0 < ⟪planarBisector e hli, A⟫) {t : ℝ} (ht : 0 < t)
    (hlt : planarMobiusRatio (InnerProductGeometry.angle (e 0) (e 1)) ((t - 1) / (t + 1)) <
      ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫) :
    ⟪planarBisector e hli, A⟫ *
        planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t <
      ⟪planarOrthBisector e hli, A⟫ := by
  have hc := (cos_half_angle_pos e hli).ne'
  have hs := sin_half_angle_pos e hli
  rw [← planarRatioFn_eq_mobius_of_pos hc hs ht, lt_div_iff₀ hX, mul_comm] at hlt
  exact hlt

omit [FiniteDimensional ℝ E] in
private lemma ratio_gt_of_mobius (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    {A : E} (hX : 0 < ⟪planarBisector e hli, A⟫) {t : ℝ} (ht : 0 < t)
    (hgt : ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫ <
      planarMobiusRatio (InnerProductGeometry.angle (e 0) (e 1)) ((t - 1) / (t + 1))) :
    ⟪planarOrthBisector e hli, A⟫ <
      ⟪planarBisector e hli, A⟫ *
        planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t := by
  have hc := (cos_half_angle_pos e hli).ne'
  have hs := sin_half_angle_pos e hli
  rw [← planarRatioFn_eq_mobius_of_pos hc hs ht, div_lt_iff₀ hX, mul_comm] at hgt
  exact hgt

private lemma lt_sub_div_add_of_gt {u₁ t : ℝ} (hr₁ : 0 < (1 + u₁) / (1 - u₁))
    (hu₁ : (((1 + u₁) / (1 - u₁)) - 1) / (((1 + u₁) / (1 - u₁)) + 1) = u₁)
    (hgt : (1 + u₁) / (1 - u₁) < t) : u₁ < (t - 1) / (t + 1) := by
  rw [← hu₁, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma sub_div_add_lt_of_lt {u₂ t : ℝ} (ht : 0 < t)
    (hu₂ : (((1 + u₂) / (1 - u₂)) - 1) / (((1 + u₂) / (1 - u₂)) + 1) = u₂)
    (hlt : t < (1 + u₂) / (1 - u₂)) : (t - 1) / (t + 1) < u₂ := by
  rw [← hu₂, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma eq_mobius_inv_of_sub_div_add {r u : ℝ} (hr : r + 1 ≠ 0)
    (h : (r - 1) / (r + 1) = u) : r = (1 + u) / (1 - u) := by
  rw [← h]; field_simp [hr]; ring

/-- **Proposition 4(i)** (`arXiv:2502.19381v2`, `cone.tex`, lines 277–278):
For a planar hyperangle $K = \mathrm{cone}(e_0, e_1)$ with non-acute aperture
$\alpha = \angle(e_0, e_1) \ge \pi / 2$, the stationary point set equals $\mathrm{int}(K)$, and
every $A \in \mathrm{int}(K)$ admits a unique stationary line, which is the strict global
minimizer of `Convex.coneSectionVolume K` on `admissibleVectors K A`. -/
theorem prop_geom4_nonacute [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2)
    (hge : Real.pi / 2 ≤ InnerProductGeometry.angle (e 0) (e 1)) :
    let K := hyperangleCone e hli hdim
    stationaryPointSet K = interior (K : Set E) ∧
      ∀ A ∈ interior (K : Set E),
        ∃ b : E, {b' : E | IsStationaryHyperplane K A b'} = {b} ∧
          IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b ∧
          ∀ b' ∈ admissibleVectors K A, b' ≠ b →
            Convex.coneSectionVolume K b < Convex.coneSectionVolume K b' := by
  intro K
  have hS : stationaryPointSet K = interior (K : Set E) := by
    refine stationaryPointSet_eq_interior_of_pi_div_two_le_angle (le_refl 2)
      e hli hdim fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hge
    · rw [InnerProductGeometry.angle_comm]; exact hge
    · exact absurd rfl hij
  refine ⟨hS, fun A hA ↦ ?_⟩
  let α := InnerProductGeometry.angle (e 0) (e 1)
  let X := ⟪planarBisector e hli, A⟫
  let Y := ⟪planarOrthBisector e hli, A⟫
  have hc := cos_half_angle_pos e hli
  have hs := sin_half_angle_pos e hli
  have hA_coord := (mem_interior_hyperangleCone_iff_abs_inner_lt e hli hdim).mp hA
  have hX_pos : 0 < X :=
    pos_of_mul_pos_right ((abs_nonneg Y).trans_lt hA_coord) (div_pos hs hc).le
  have hYX : |Y / X| < Real.sin (α / 2) / Real.cos (α / 2) := by
    rw [abs_div, abs_of_pos hX_pos, div_lt_iff₀ hX_pos]; exact hA_coord
  have hmono := planarMobiusRatio_strictMonoOn_nonacute
    (angle_pos_of_linearIndependent e hli) (angle_lt_pi_of_linearIndependent e hli) hge
  have hmem_img : Y / X ∈ Ioo (planarMobiusRatio α (-1)) (planarMobiusRatio α 1) := by
    rw [planarMobiusRatio_neg_one, planarMobiusRatio_one]
    exact abs_lt.mp hYX
  obtain ⟨u₀, hu₀_cc, hu₀_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    (continuous_planarMobiusRatio hs).continuousOn ⟨hmem_img.1.le, hmem_img.2.le⟩
  have hu₀_oo : u₀ ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hu₀_cc.1 fun heq ↦ ?_, lt_of_le_of_ne hu₀_cc.2 fun heq ↦ ?_⟩
    · rw [← heq] at hu₀_eq; change planarMobiusRatio α (-1) = Y / X at hu₀_eq
      rw [hu₀_eq] at hmem_img; exact lt_irrefl _ hmem_img.1
    · rw [heq] at hu₀_eq; change planarMobiusRatio α 1 = Y / X at hu₀_eq
      rw [hu₀_eq] at hmem_img; exact lt_irrefl _ hmem_img.2
  let r₀ := (1 + u₀) / (1 - u₀)
  have hr₀ : 0 < r₀ := mobius_inv_pos hu₀_oo
  have hrat : Y / X = planarRatioFn α r₀ := by
    rw [planarRatioFn_eq_mobius hc.ne' hs hu₀_oo.2.ne, hu₀_eq]
  have hstat₀ : IsStationaryHyperplane K A (planarAdmissibleVec e hli A r₀) :=
    isStationaryHyperplane_planarAdmissibleVec e hli hdim hr₀ hX_pos hrat
  have hd₀ : 0 < planarUnitRayCoord e hli A r₀ :=
    ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₀).mp
      ⟨hstat₀.1, hstat₀.2.1⟩).2
  have hr₀u := mobius_inv_sub_div_add hu₀_oo.2.ne
  have hmin₀ := strictGlobalMin_of_unique_sign_change e hli hdim hr₀ hd₀
    (fun t ht hlt _ ↦ ratio_lt_of_mobius e hli hX_pos ht (by
      have hut := mobius_map_mem_Ioo ht
      rw [← hu₀_eq]
      exact hmono ⟨hut.1.le, hut.2.le⟩ hu₀_cc (sub_div_add_lt_of_lt ht hr₀u hlt)))
    (fun t hgt _ ↦ ratio_gt_of_mobius e hli hX_pos (hr₀.trans hgt) (by
      have hut := mobius_map_mem_Ioo (hr₀.trans hgt)
      rw [← hu₀_eq]
      exact hmono hu₀_cc ⟨hut.1.le, hut.2.le⟩ (lt_sub_div_add_of_gt hr₀ hr₀u hgt)))
  refine ⟨planarAdmissibleVec e hli A r₀, ?_, hmin₀.1, hmin₀.2⟩
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hstat ↦ ?_, fun hbeq ↦ hbeq ▸ hstat₀⟩
  obtain ⟨hr, hbeq, hgu⟩ := mobius_param_of_isStationary e hli hdim hstat
  set r := planarRatioCoord e b
  have hu := mobius_map_mem_Ioo hr
  have heq_u : (r - 1) / (r + 1) = u₀ :=
    hmono.injOn ⟨hu.1.le, hu.2.le⟩ hu₀_cc (hgu.trans hu₀_eq.symm)
  rw [hbeq, eq_mobius_inv_of_sub_div_add (by positivity) heq_u]

/-- **Proposition 4(ii), stationary point set** (`arXiv:2502.19381v2`, `cone.tex`, line 280):
For an acute planar hyperangle ($\alpha < \pi / 2$), `stationaryPointSet K = T \ {0}`. -/
theorem stationaryPointSet_eq_planarEnlargedCone_sdiff_zero [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2)
    (hacute : InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2) :
    stationaryPointSet (hyperangleCone e hli hdim) =
      (planarEnlargedCone e hli : Set E) \ {0} := by
  set α := InnerProductGeometry.angle (e 0) (e 1)
  have h0 := angle_pos_of_linearIndependent e hli
  have hc := cos_half_angle_pos e hli
  have hs := sin_half_angle_pos e hli
  ext A
  rw [mem_stationaryPointSet, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
    mem_planarEnlargedCone_iff_abs_inner_le e hli hdim]
  constructor
  · rintro ⟨b, hstat⟩
    obtain ⟨hb_dual, hX_pos, hrat, hA_hyp⟩ :=
      (isStationaryHyperplane_finrank_two_iff_planarRatioFn e hli hdim).mp hstat
    have hA_ne : A ≠ 0 := by
      rintro rfl; have h0' := Convex.mem_coneHyperplane.mp hA_hyp; simp at h0'
    obtain ⟨hr, _, _⟩ := eq_planarAdmissibleVec_of_mem_admissibleVectors e hli hdim
      ⟨hb_dual, hA_hyp⟩
    have hu := mobius_map_mem_Ioo hr
    have hle := planarMobiusRatio_abs_le_tan_acute h0 hacute hu
    rw [← planarRatioFn_eq_mobius_of_pos hc.ne' hs hr, ← hrat, abs_div, abs_of_pos hX_pos,
      div_le_iff₀ hX_pos] at hle
    exact ⟨hle, hA_ne⟩
  · rintro ⟨hT, hA_ne⟩
    have htan_pos : 0 < Real.tan (planarSectorHalfAngle α) :=
      Real.tan_eq_sin_div_cos _ ▸
        div_pos (sin_planarSectorHalfAngle_pos _) (cos_planarSectorHalfAngle_pos _)
    have hX_pos := pos_bisector_of_abs_orth_le e hli hdim hA_ne htan_pos hT
    have hy : |⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫| ≤
        Real.tan (planarSectorHalfAngle α) := by
      rw [abs_div, abs_of_pos hX_pos, div_le_iff₀ hX_pos]; exact hT
    have hcrit := planarCritU_mem_Ioo h0 hacute
    have hcont : ContinuousOn (planarMobiusRatio α)
        (Icc (-planarCritU α) (planarCritU α)) :=
      (continuous_planarMobiusRatio hs).continuousOn
    have hy_mem : ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫ ∈
        Icc (planarMobiusRatio α (-planarCritU α)) (planarMobiusRatio α (planarCritU α)) :=
      ⟨by rw [planarMobiusRatio_neg_critU hs hc]; exact (abs_le.mp hy).1,
       by rw [planarMobiusRatio_critU hs hc]; exact (abs_le.mp hy).2⟩
    obtain ⟨u, hu_cc, hu_eq⟩ := intermediate_value_Icc (by linarith [hcrit.1]) hcont hy_mem
    have hu_oo : u ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hu_cc.1, hcrit.2], by linarith [hu_cc.2, hcrit.2]⟩
    let r := (1 + u) / (1 - u)
    refine ⟨planarAdmissibleVec e hli A r,
      isStationaryHyperplane_planarAdmissibleVec e hli hdim (mobius_inv_pos hu_oo) hX_pos ?_⟩
    rw [planarRatioFn_eq_mobius hc.ne' hs hu_oo.2.ne, hu_eq]

/-- **Proposition 4(ii), bullet 1** (`arXiv:2502.19381v2`, `cone.tex`, line 282):
For an acute planar hyperangle ($\alpha < \pi / 2$) and $A \in K \setminus \{0\}$, there exists
a unique stationary line through $A$, which is the strict global minimizer of cross-section
length. -/
theorem prop_geom4_acute_mem_cone [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2)
    (hacute : InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2)
    {A : E} (hA : A ∈ (hyperangleCone e hli hdim : Set E) \ {0}) :
    let K := hyperangleCone e hli hdim
    ∃ b : E, {b' : E | IsStationaryHyperplane K A b'} = {b} ∧
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b ∧
      ∀ b' ∈ admissibleVectors K A, b' ≠ b →
        Convex.coneSectionVolume K b < Convex.coneSectionVolume K b' := by
  intro K
  have h0 := angle_pos_of_linearIndependent e hli
  have hc := cos_half_angle_pos e hli
  have hs := sin_half_angle_pos e hli
  have hAK := (mem_hyperangleCone_iff_abs_inner_le e hli hdim).mp hA.1
  have hX_pos := pos_bisector_of_abs_orth_le e hli hdim hA.2 (div_pos hs hc) hAK
  have hy : |⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫| ≤
      Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) /
        Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) := by
    rw [abs_div, abs_of_pos hX_pos, div_le_iff₀ hX_pos]; exact hAK
  obtain ⟨u₀, hu₀, hu₀_eq, hL_u, hR_u⟩ := mobius_acute_roots_interior_cone h0 hacute hy
  have hcrit := planarCritU_mem_Ioo h0 hacute
  have hu₀_oo : u₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu₀.1, hcrit.2], by linarith [hu₀.2, hcrit.2]⟩
  let r₀ := (1 + u₀) / (1 - u₀)
  have hr₀ : 0 < r₀ := mobius_inv_pos hu₀_oo
  have hrat₀ : ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫ =
      planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) r₀ := by
    rw [planarRatioFn_eq_mobius hc.ne' hs hu₀_oo.2.ne, hu₀_eq]
  have hstat₀ := isStationaryHyperplane_planarAdmissibleVec e hli hdim hr₀ hX_pos hrat₀
  have hd₀ := ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₀).mp
    ⟨hstat₀.1, hstat₀.2.1⟩).2
  have hr₀u := mobius_inv_sub_div_add hu₀_oo.2.ne
  have hmin₀ := strictGlobalMin_of_unique_sign_change e hli hdim hr₀ hd₀
    (fun t ht hlt _ ↦ ratio_lt_of_mobius e hli hX_pos ht
      (hL_u _ ⟨(mobius_map_mem_Ioo ht).1, sub_div_add_lt_of_lt ht hr₀u hlt⟩))
    (fun t hgt _ ↦ ratio_gt_of_mobius e hli hX_pos (hr₀.trans hgt)
      (hR_u _ ⟨lt_sub_div_add_of_gt hr₀ hr₀u hgt, (mobius_map_mem_Ioo (hr₀.trans hgt)).2⟩))
  refine ⟨planarAdmissibleVec e hli A r₀, ?_, hmin₀.1, hmin₀.2⟩
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hstat ↦ ?_, fun hbeq ↦ hbeq ▸ hstat₀⟩
  obtain ⟨hr, hbeq, hgu⟩ := mobius_param_of_isStationary e hli hdim hstat
  set r := planarRatioCoord e b
  have hu := mobius_map_mem_Ioo hr
  have heq_u : (r - 1) / (r + 1) = u₀ := by
    rcases lt_trichotomy ((r - 1) / (r + 1)) u₀ with hlt | heq | hgt
    · exact absurd hgu (hL_u _ ⟨hu.1, hlt⟩).ne
    · exact heq
    · exact absurd hgu (hR_u _ ⟨hgt, hu.2⟩).ne'
  rw [hbeq, eq_mobius_inv_of_sub_div_add (by positivity) heq_u]

private lemma gap_unique_stationary_pair [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A : E}
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo (-1 : ℝ) 1) (hu₂ : u₂ ∈ Ioo (-1 : ℝ) 1) (hu₁₂ : u₁ < u₂)
    (hX : 0 < ⟪planarBisector e hli, A⟫)
    (heq1 : planarMobiusRatio (InnerProductGeometry.angle (e 0) (e 1)) u₁ =
      ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫)
    (heq2 : planarMobiusRatio (InnerProductGeometry.angle (e 0) (e 1)) u₂ =
      ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫)
    (hA_int : ∀ u ∈ Ioo (-1 : ℝ) u₁,
      planarMobiusRatio (InnerProductGeometry.angle (e 0) (e 1)) u ≠
        ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫)
    (hB_int : ∀ u ∈ Ioo u₁ u₂,
      planarMobiusRatio (InnerProductGeometry.angle (e 0) (e 1)) u ≠
        ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫)
    (hC_int : ∀ u ∈ Ioo u₂ 1,
      planarMobiusRatio (InnerProductGeometry.angle (e 0) (e 1)) u ≠
        ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫) :
    let K := hyperangleCone e hli hdim
    let r₁ := (1 + u₁) / (1 - u₁)
    let r₂ := (1 + u₂) / (1 - u₂)
    r₁ < r₂ ∧
      planarAdmissibleVec e hli A r₁ ≠ planarAdmissibleVec e hli A r₂ ∧
      {b : E | IsStationaryHyperplane K A b} =
        {planarAdmissibleVec e hli A r₁, planarAdmissibleVec e hli A r₂} := by
  intro K r₁ r₂
  have hc := (cos_half_angle_pos e hli).ne'
  have hs := sin_half_angle_pos e hli
  have hr₁ : 0 < r₁ := mobius_inv_pos hu₁
  have hr₂ : 0 < r₂ := mobius_inv_pos hu₂
  have hr₁₂ : r₁ < r₂ := mobius_strictMonoOn hu₁ hu₂ hu₁₂
  have hstat₁ := isStationaryHyperplane_planarAdmissibleVec e hli hdim hr₁ hX
    (by rw [planarRatioFn_eq_mobius hc hs hu₁.2.ne, heq1])
  have hstat₂ := isStationaryHyperplane_planarAdmissibleVec e hli hdim hr₂ hX
    (by rw [planarRatioFn_eq_mobius hc hs hu₂.2.ne, heq2])
  have hd₁ := ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₁).mp
    ⟨hstat₁.1, hstat₁.2.1⟩).2
  have hd₂ := ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₂).mp
    ⟨hstat₂.1, hstat₂.2.1⟩).2
  have hne : planarAdmissibleVec e hli A r₁ ≠ planarAdmissibleVec e hli A r₂ := fun heq ↦ by
    have h1 := planarRatioCoord_planarAdmissibleVec e hli hdim hr₁ hd₁
    have h2 := planarRatioCoord_planarAdmissibleVec e hli hdim hr₂ hd₂
    rw [heq] at h1; linarith
  refine ⟨hr₁₂, hne, ?_⟩
  ext b; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hstat
    obtain ⟨hr, hbeq, hgu⟩ := mobius_param_of_isStationary e hli hdim hstat
    set r := planarRatioCoord e b
    have hu := mobius_map_mem_Ioo hr
    by_cases h1 : (r - 1) / (r + 1) = u₁
    · left; rw [hbeq, eq_mobius_inv_of_sub_div_add (by positivity) h1]
    · by_cases h2 : (r - 1) / (r + 1) = u₂
      · right; rw [hbeq, eq_mobius_inv_of_sub_div_add (by positivity) h2]
      · exfalso
        rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
        · exact hA_int _ ⟨hu.1, hlt1⟩ hgu
        · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
          · exact hB_int _ ⟨hgt1, hlt2⟩ hgu
          · exact hC_int _ ⟨hgt2, hu.2⟩ hgu
  · rintro (rfl | rfl) <;> assumption

/-- **Proposition 4(ii), bullet 2** (`arXiv:2502.19381v2`, `cone.tex`, line 284):
For an acute planar hyperangle ($\alpha < \pi / 2$) and $A \in \mathrm{int}(T) \setminus K$,
there exist exactly two stationary lines through $A$: one strict local minimizer and one strict
local maximizer of `Convex.coneSectionVolume K` on `admissibleVectors K A`. -/
theorem prop_geom4_acute_mem_interior_sdiff [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2)
    (hacute : InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2)
    {A : E} (hA : A ∈ interior (planarEnlargedCone e hli : Set E) \
      (hyperangleCone e hli hdim : Set E)) :
    let K := hyperangleCone e hli hdim
    ∃ b_min b_max : E, b_min ≠ b_max ∧
      {b : E | IsStationaryHyperplane K A b} = {b_min, b_max} ∧
      (IsLocalMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b_min ∧
        ∃ ρ > 0, ∀ b ∈ admissibleVectors K A, b ∈ Metric.ball b_min ρ → b ≠ b_min →
          Convex.coneSectionVolume K b_min < Convex.coneSectionVolume K b) ∧
      (IsLocalMaxOn (Convex.coneSectionVolume K) (admissibleVectors K A) b_max ∧
        ∃ ρ > 0, ∀ b ∈ admissibleVectors K A, b ∈ Metric.ball b_max ρ → b ≠ b_max →
          Convex.coneSectionVolume K b < Convex.coneSectionVolume K b_max) := by
  intro K
  have h0 := angle_pos_of_linearIndependent e hli
  have hc := cos_half_angle_pos e hli
  have hs := sin_half_angle_pos e hli
  set α := InnerProductGeometry.angle (e 0) (e 1)
  set X := ⟪planarBisector e hli, A⟫
  set Y := ⟪planarOrthBisector e hli, A⟫
  have hT_int := (mem_interior_planarEnlargedCone_iff_abs_inner_lt e hli hdim).mp hA.1
  have hK_not : (Real.sin (α / 2) / Real.cos (α / 2)) * X < |Y| := by
    have := hA.2
    rw [SetLike.mem_coe, mem_hyperangleCone_iff_abs_inner_le e hli hdim] at this
    exact lt_of_not_ge this
  have htan_pos : 0 < Real.tan (planarSectorHalfAngle α) :=
    Real.tan_eq_sin_div_cos _ ▸
      div_pos (sin_planarSectorHalfAngle_pos _) (cos_planarSectorHalfAngle_pos _)
  have hX_pos : 0 < X := pos_of_mul_pos_right ((abs_nonneg Y).trans_lt hT_int) htan_pos.le
  have hy_lt : |Y / X| < Real.tan (planarSectorHalfAngle α) := by
    rw [abs_div, abs_of_pos hX_pos, div_lt_iff₀ hX_pos]; exact hT_int
  have hy_gt : Real.sin (α / 2) / Real.cos (α / 2) < |Y / X| := by
    rw [abs_div, abs_of_pos hX_pos, lt_div_iff₀ hX_pos]; exact hK_not
  have hcrit := planarCritU_mem_Ioo h0 hacute
  rcases le_or_gt 0 (Y / X) with hYX_nn | hYX_neg
  · rw [abs_of_nonneg hYX_nn] at hy_gt hy_lt
    obtain ⟨u₁, hu₁, u₂, hu₂, heq1, heq2, hA1, hB1, hC1⟩ :=
      mobius_acute_roots_pos_gap h0 hacute hy_gt hy_lt
    have hu₁_oo : u₁ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hu₁.1, hcrit.2], by linarith [hu₁.2, hcrit.2]⟩
    have hu₂_oo : u₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu₂.1, hcrit.1], hu₂.2⟩
    let r₁ := (1 + u₁) / (1 - u₁)
    let r₂ := (1 + u₂) / (1 - u₂)
    obtain ⟨hr₁₂, hne, hset⟩ := gap_unique_stationary_pair e hli hdim hu₁_oo hu₂_oo
      (hu₁.2.trans hu₂.1) hX_pos heq1 heq2
      (fun u hu ↦ (hA1 u hu).ne) (fun u hu ↦ (hB1 u hu).ne') (fun u hu ↦ (hC1 u hu).ne)
    have hr₁ := mobius_inv_pos hu₁_oo
    have hr₂ := mobius_inv_pos hu₂_oo
    have hr₁u := mobius_inv_sub_div_add hu₁_oo.2.ne
    have hr₂u := mobius_inv_sub_div_add hu₂_oo.2.ne
    have hstat₁ : IsStationaryHyperplane K A (planarAdmissibleVec e hli A r₁) := by
      have hm := hset.symm.subset (mem_insert _ _); exact hm
    have hstat₂ : IsStationaryHyperplane K A (planarAdmissibleVec e hli A r₂) := by
      have hm := hset.symm.subset (mem_insert_of_mem _ (mem_singleton _)); exact hm
    have hd₁ := ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₁).mp
      ⟨hstat₁.1, hstat₁.2.1⟩).2
    have hd₂ := ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₂).mp
      ⟨hstat₂.1, hstat₂.2.1⟩).2
    refine ⟨planarAdmissibleVec e hli A r₁, planarAdmissibleVec e hli A r₂, hne, hset, ?_, ?_⟩
    · exact strictLocalMin_of_ratio_sign_change e hli hdim (half_pos hr₁) (half_lt_self hr₁)
        hr₁₂ hd₁
        (fun t ht ↦ ratio_lt_of_mobius e hli hX_pos ((half_pos hr₁).trans ht.1)
          (hA1 _ ⟨(mobius_map_mem_Ioo ((half_pos hr₁).trans ht.1)).1,
            sub_div_add_lt_of_lt ((half_pos hr₁).trans ht.1) hr₁u ht.2⟩))
        (fun t ht ↦ ratio_gt_of_mobius e hli hX_pos (hr₁.trans ht.1)
          (hB1 _ ⟨lt_sub_div_add_of_gt hr₁ hr₁u ht.1,
            sub_div_add_lt_of_lt (hr₁.trans ht.1) hr₂u ht.2⟩))
    · exact strictLocalMax_of_ratio_sign_change e hli hdim hr₁ hr₁₂ (lt_add_one r₂) hd₂
        (fun t ht ↦ ratio_gt_of_mobius e hli hX_pos (hr₁.trans ht.1)
          (hB1 _ ⟨lt_sub_div_add_of_gt hr₁ hr₁u ht.1,
            sub_div_add_lt_of_lt (hr₁.trans ht.1) hr₂u ht.2⟩))
        (fun t ht ↦ ratio_lt_of_mobius e hli hX_pos (hr₂.trans ht.1)
          (hC1 _ ⟨lt_sub_div_add_of_gt hr₂ hr₂u ht.1,
            (mobius_map_mem_Ioo (hr₂.trans ht.1)).2⟩))
  · rw [abs_of_neg hYX_neg] at hy_gt hy_lt
    obtain ⟨u₁, hu₁, u₂, hu₂, heq1, heq2, hA1, hB1, hC1⟩ :=
      mobius_acute_roots_neg_gap h0 hacute (by linarith) (by linarith)
    have hu₁_oo : u₁ ∈ Ioo (-1 : ℝ) 1 := ⟨hu₁.1, by linarith [hu₁.2, hcrit.1]⟩
    have hu₂_oo : u₂ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hu₂.1, hcrit.2], by linarith [hu₂.2, hcrit.2]⟩
    let r₁ := (1 + u₁) / (1 - u₁)
    let r₂ := (1 + u₂) / (1 - u₂)
    obtain ⟨hr₁₂, hne, hset⟩ := gap_unique_stationary_pair e hli hdim hu₁_oo hu₂_oo
      (hu₁.2.trans hu₂.1) hX_pos heq1 heq2
      (fun u hu ↦ (hA1 u hu).ne') (fun u hu ↦ (hB1 u hu).ne) (fun u hu ↦ (hC1 u hu).ne')
    have hr₁ := mobius_inv_pos hu₁_oo
    have hr₂ := mobius_inv_pos hu₂_oo
    have hr₁u := mobius_inv_sub_div_add hu₁_oo.2.ne
    have hr₂u := mobius_inv_sub_div_add hu₂_oo.2.ne
    have hstat₁ : IsStationaryHyperplane K A (planarAdmissibleVec e hli A r₁) := by
      have hm := hset.symm.subset (mem_insert _ _); exact hm
    have hstat₂ : IsStationaryHyperplane K A (planarAdmissibleVec e hli A r₂) := by
      have hm := hset.symm.subset (mem_insert_of_mem _ (mem_singleton _)); exact hm
    have hd₁ := ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₁).mp
      ⟨hstat₁.1, hstat₁.2.1⟩).2
    have hd₂ := ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₂).mp
      ⟨hstat₂.1, hstat₂.2.1⟩).2
    refine ⟨planarAdmissibleVec e hli A r₂, planarAdmissibleVec e hli A r₁, hne.symm,
      hset.trans (Set.pair_comm _ _), ?_, ?_⟩
    · exact strictLocalMin_of_ratio_sign_change e hli hdim hr₁ hr₁₂ (lt_add_one r₂) hd₂
        (fun t ht ↦ ratio_lt_of_mobius e hli hX_pos (hr₁.trans ht.1)
          (hB1 _ ⟨lt_sub_div_add_of_gt hr₁ hr₁u ht.1,
            sub_div_add_lt_of_lt (hr₁.trans ht.1) hr₂u ht.2⟩))
        (fun t ht ↦ ratio_gt_of_mobius e hli hX_pos (hr₂.trans ht.1)
          (hC1 _ ⟨lt_sub_div_add_of_gt hr₂ hr₂u ht.1,
            (mobius_map_mem_Ioo (hr₂.trans ht.1)).2⟩))
    · exact strictLocalMax_of_ratio_sign_change e hli hdim (half_pos hr₁) (half_lt_self hr₁)
        hr₁₂ hd₁
        (fun t ht ↦ ratio_gt_of_mobius e hli hX_pos ((half_pos hr₁).trans ht.1)
          (hA1 _ ⟨(mobius_map_mem_Ioo ((half_pos hr₁).trans ht.1)).1,
            sub_div_add_lt_of_lt ((half_pos hr₁).trans ht.1) hr₁u ht.2⟩))
        (fun t ht ↦ ratio_lt_of_mobius e hli hX_pos (hr₁.trans ht.1)
          (hB1 _ ⟨lt_sub_div_add_of_gt hr₁ hr₁u ht.1,
            sub_div_add_lt_of_lt (hr₁.trans ht.1) hr₂u ht.2⟩))

/-- **Proposition 4(ii), bullet 3** (`arXiv:2502.19381v2`, `cone.tex`, line 286):
For an acute planar hyperangle ($\alpha < \pi / 2$) and $A \in \partial T \setminus \{0\}$,
there exists a unique stationary line through $A$, which is a saddle point (neither a local
minimum nor a local maximum of `Convex.coneSectionVolume K` on `admissibleVectors K A`). -/
theorem prop_geom4_acute_mem_frontier [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2)
    (hacute : InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2)
    {A : E} (hA : A ∈ frontier (planarEnlargedCone e hli : Set E) \ {0}) :
    let K := hyperangleCone e hli hdim
    ∃ b : E, {b' : E | IsStationaryHyperplane K A b'} = {b} ∧
      ¬ IsLocalExtrOn (Convex.coneSectionVolume K) (admissibleVectors K A) b := by
  intro K
  have h0 := angle_pos_of_linearIndependent e hli
  have hc := cos_half_angle_pos e hli
  have hs := sin_half_angle_pos e hli
  have hfr := (mem_frontier_planarEnlargedCone_iff_abs_inner_eq e hli hdim).mp hA.1
  have htan_pos : 0 < Real.tan (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) :=
    Real.tan_eq_sin_div_cos _ ▸
      div_pos (sin_planarSectorHalfAngle_pos _) (cos_planarSectorHalfAngle_pos _)
  have hX_pos := pos_bisector_of_abs_orth_le e hli hdim hA.2 htan_pos hfr.le
  set α := InnerProductGeometry.angle (e 0) (e 1)
  set X := ⟪planarBisector e hli, A⟫
  set Y := ⟪planarOrthBisector e hli, A⟫
  have hy_abs : |Y / X| = Real.tan (planarSectorHalfAngle α) := by
    rw [abs_div, abs_of_pos hX_pos, div_eq_iff hX_pos.ne']; exact hfr
  have hcrit := planarCritU_mem_Ioo h0 hacute
  obtain ⟨hL, hM, hR⟩ := planarMobiusRatio_monotone_acute h0 hacute
  have hval := planarMobiusRatio_critU hs hc
  have hvaln := planarMobiusRatio_neg_critU hs hc
  have hsc_lt : Real.sin (α / 2) / Real.cos (α / 2) < Real.tan (planarSectorHalfAngle α) := by
    rw [← Real.tan_eq_sin_div_cos]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (half_pos h0).le
      (planarSectorHalfAngle_lt_pi_div_two α) (half_angle_lt_planarSectorHalfAngle h0 hacute)
  have hopen : IsOpen {t : ℝ | 0 < t ∧ 0 < planarUnitRayCoord e hli A t} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (continuous_planarUnitRayCoord e hli A))
  rcases eq_or_eq_neg_of_abs_eq hy_abs with hy_pos | hy_neg
  · let u₀ := planarCritU α
    have hu₀_oo : u₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hcrit.1], hcrit.2⟩
    let r₀ := (1 + u₀) / (1 - u₀)
    have hr₀ : 0 < r₀ := mobius_inv_pos hu₀_oo
    have hr₀u := mobius_inv_sub_div_add hu₀_oo.2.ne
    have hstat₀ := isStationaryHyperplane_planarAdmissibleVec e hli hdim hr₀ hX_pos
      (by rw [planarRatioFn_eq_mobius hc.ne' hs hu₀_oo.2.ne, hy_pos, hval])
    have hd₀ := ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₀).mp
      ⟨hstat₀.1, hstat₀.2.1⟩).2
    have hstrict_lt : ∀ u ∈ Ioo (-1 : ℝ) 1, u ≠ u₀ →
        planarMobiusRatio α u < Real.tan (planarSectorHalfAngle α) := by
      intro u hu hne
      by_cases h1 : u ≤ -u₀
      · have : planarMobiusRatio α u < -(Real.sin (α / 2) / Real.cos (α / 2)) := by
          rw [← planarMobiusRatio_neg_one]
          exact hL ⟨le_rfl, by linarith [hcrit.2]⟩ ⟨hu.1.le, h1⟩ hu.1
        linarith [div_pos hs hc]
      · push Not at h1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [← hval]; exact hM ⟨h1.le, hlt.le⟩ ⟨by linarith [hcrit.1], le_rfl⟩ hlt
        · rw [← hval]; exact hR ⟨le_rfl, hcrit.2.le⟩ ⟨hgt.le, hu.2.le⟩ hgt
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen r₀ ⟨hr₀, hd₀⟩
    have hnear : ∀ t, |t - r₀| < δ → 0 < t ∧ 0 < planarUnitRayCoord e hli A t := fun t ht ↦
      hδ_sub (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    have hrat_lt : ∀ t, |t - r₀| < δ → t ≠ r₀ → X * planarRatioFn α t < Y := fun t ht hne ↦
      ratio_lt_of_mobius e hli hX_pos (hnear t ht).1 (by
        rw [hy_pos]
        exact hstrict_lt _ (mobius_map_mem_Ioo (hnear t ht).1) fun heq ↦ hne (by
          rw [← hr₀u, div_eq_div_iff (by linarith [(hnear t ht).1]) (by linarith)] at heq
          linarith))
    refine ⟨planarAdmissibleVec e hli A r₀, ?_,
      not_isLocalExtrOn_of_ratio_lt_near e hli hdim hr₀ hd₀ hδ hnear hrat_lt⟩
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hstat ↦ ?_, fun hbeq ↦ hbeq ▸ hstat₀⟩
    obtain ⟨hr, hbeq, hgu⟩ := mobius_param_of_isStationary e hli hdim hstat
    set r := planarRatioCoord e b
    have heq_u : (r - 1) / (r + 1) = u₀ := by_contra fun hne ↦
      (hstrict_lt _ (mobius_map_mem_Ioo hr) hne).ne (hgu.trans hy_pos)
    rw [hbeq, eq_mobius_inv_of_sub_div_add (by positivity) heq_u]
  · let u₀ := -planarCritU α
    have hu₀_oo : u₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hcrit.2], by linarith [hcrit.1]⟩
    let r₀ := (1 + u₀) / (1 - u₀)
    have hr₀ : 0 < r₀ := mobius_inv_pos hu₀_oo
    have hr₀u := mobius_inv_sub_div_add hu₀_oo.2.ne
    have hstat₀ := isStationaryHyperplane_planarAdmissibleVec e hli hdim hr₀ hX_pos
      (by rw [planarRatioFn_eq_mobius hc.ne' hs hu₀_oo.2.ne, hy_neg, hvaln])
    have hd₀ := ((planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₀).mp
      ⟨hstat₀.1, hstat₀.2.1⟩).2
    have hstrict_gt : ∀ u ∈ Ioo (-1 : ℝ) 1, u ≠ u₀ →
        -Real.tan (planarSectorHalfAngle α) < planarMobiusRatio α u := by
      intro u hu hne
      by_cases h1 : planarCritU α ≤ u
      · have : Real.sin (α / 2) / Real.cos (α / 2) < planarMobiusRatio α u := by
          rw [← planarMobiusRatio_one]
          exact hR ⟨h1, hu.2.le⟩ ⟨hcrit.2.le, le_rfl⟩ hu.2
        linarith [div_pos hs hc]
      · push Not at h1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [← hvaln]; exact hL ⟨hu.1.le, hlt.le⟩ ⟨by linarith [hcrit.2], le_rfl⟩ hlt
        · rw [← hvaln]; exact hM ⟨le_rfl, by linarith [hcrit.1]⟩ ⟨hgt.le, h1.le⟩ hgt
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen r₀ ⟨hr₀, hd₀⟩
    have hnear : ∀ t, |t - r₀| < δ → 0 < t ∧ 0 < planarUnitRayCoord e hli A t := fun t ht ↦
      hδ_sub (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    have hrat_gt : ∀ t, |t - r₀| < δ → t ≠ r₀ → Y < X * planarRatioFn α t := fun t ht hne ↦
      ratio_gt_of_mobius e hli hX_pos (hnear t ht).1 (by
        rw [hy_neg]
        exact hstrict_gt _ (mobius_map_mem_Ioo (hnear t ht).1) fun heq ↦ hne (by
          rw [← hr₀u, div_eq_div_iff (by linarith [(hnear t ht).1]) (by linarith)] at heq
          linarith))
    refine ⟨planarAdmissibleVec e hli A r₀, ?_,
      not_isLocalExtrOn_of_ratio_gt_near e hli hdim hr₀ hd₀ hδ hnear hrat_gt⟩
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hstat ↦ ?_, fun hbeq ↦ hbeq ▸ hstat₀⟩
    obtain ⟨hr, hbeq, hgu⟩ := mobius_param_of_isStationary e hli hdim hstat
    set r := planarRatioCoord e b
    have heq_u : (r - 1) / (r + 1) = u₀ := by_contra fun hne ↦
      (hstrict_gt _ (mobius_map_mem_Ioo hr) hne).ne' (hgu.trans hy_neg)
    rw [hbeq, eq_mobius_inv_of_sub_div_add (by positivity) heq_u]

/-- **Proposition 4(ii)** (`arXiv:2502.19381v2`, `cone.tex`, lines 280–287):
Complete classification for an acute planar hyperangle $K = \mathrm{cone}(e_0, e_1)$ with
$\alpha = \angle(e_0, e_1) < \pi / 2$ and enlarged sector $T = \mathrm{planarEnlargedCone}$. -/
theorem prop_geom4_acute [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2)
    (hacute : InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2) :
    let K := hyperangleCone e hli hdim
    let T := planarEnlargedCone e hli
    (K : Set E) ⊂ (T : Set E) ∧
      stationaryPointSet K = (T : Set E) \ {0} ∧
      (∀ A ∈ (K : Set E) \ {0},
        ∃ b : E, {b' : E | IsStationaryHyperplane K A b'} = {b} ∧
          IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b ∧
          ∀ b' ∈ admissibleVectors K A, b' ≠ b →
            Convex.coneSectionVolume K b < Convex.coneSectionVolume K b') ∧
      (∀ A ∈ interior (T : Set E) \ (K : Set E),
        ∃ b_min b_max : E, b_min ≠ b_max ∧
          {b : E | IsStationaryHyperplane K A b} = {b_min, b_max} ∧
          (IsLocalMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b_min ∧
            ∃ ρ > 0, ∀ b ∈ admissibleVectors K A, b ∈ Metric.ball b_min ρ → b ≠ b_min →
              Convex.coneSectionVolume K b_min < Convex.coneSectionVolume K b) ∧
          (IsLocalMaxOn (Convex.coneSectionVolume K) (admissibleVectors K A) b_max ∧
            ∃ ρ > 0, ∀ b ∈ admissibleVectors K A, b ∈ Metric.ball b_max ρ → b ≠ b_max →
              Convex.coneSectionVolume K b < Convex.coneSectionVolume K b_max)) ∧
      (∀ A ∈ frontier (T : Set E) \ {0},
        ∃ b : E, {b' : E | IsStationaryHyperplane K A b'} = {b} ∧
          ¬ IsLocalExtrOn (Convex.coneSectionVolume K) (admissibleVectors K A) b) :=
  ⟨hyperangleCone_ssubset_planarEnlargedCone e hli hdim hacute,
    stationaryPointSet_eq_planarEnlargedCone_sdiff_zero e hli hdim hacute,
    fun _ hA ↦ prop_geom4_acute_mem_cone e hli hdim hacute hA,
    fun _ hA ↦ prop_geom4_acute_mem_interior_sdiff e hli hdim hacute hA,
    fun _ hA ↦ prop_geom4_acute_mem_frontier e hli hdim hacute hA⟩

end PlanarClassification

/-! ### Concrete intended-domain witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Two-dimensional Euclidean ambient space for concrete planar cone witnesses. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Ambient dimension of `E2`. -/
lemma finrank_E2 : Module.finrank ℝ E2 = 2 := by
  simp [E2]

private lemma toLp2_inner (a b c d : ℝ) :
    ⟪(WithLp.toLp 2 ![a, b] : E2), (WithLp.toLp 2 ![c, d] : E2)⟫ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Concrete non-acute witness in `EuclideanSpace ℝ (Fin 2)`: the standard first quadrant
$\angle(e_0, e_1) = \pi / 2$ instantiates `prop_geom4_nonacute` with an explicit interior point
$A = (1, 1)$. -/
theorem witness_planarCone_nonacute :
    ∃ (e : Fin 2 → E2) (hli : LinearIndependent ℝ e) (A : E2),
      Real.pi / 2 ≤ InnerProductGeometry.angle (e 0) (e 1) ∧
      A ∈ interior (hyperangleCone e hli finrank_E2 : Set E2) ∧
        stationaryPointSet (hyperangleCone e hli finrank_E2) =
          interior (hyperangleCone e hli finrank_E2 : Set E2) ∧
        ∃ b : E2,
          {b' : E2 | IsStationaryHyperplane (hyperangleCone e hli finrank_E2) A b'} = {b} ∧
          IsMinOn (Convex.coneSectionVolume (hyperangleCone e hli finrank_E2))
            (admissibleVectors (hyperangleCone e hli finrank_E2) A) b ∧
          ∀ b' ∈ admissibleVectors (hyperangleCone e hli finrank_E2) A, b' ≠ b →
            Convex.coneSectionVolume (hyperangleCone e hli finrank_E2) b <
              Convex.coneSectionVolume (hyperangleCone e hli finrank_E2) b' := by
  let e : Fin 2 → E2 := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : E2 ↦ v.ofLp 0) hc
    have h1 := congrArg (fun v : E2 ↦ v.ofLp 1) hc
    simp [e, Fin.sum_univ_two] at h0 h1
    fin_cases i <;> assumption
  have hge : Real.pi / 2 ≤ InnerProductGeometry.angle (e 0) (e 1) := by
    rw [(InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp (by
      change ⟪(WithLp.toLp 2 ![1, 0] : E2), (WithLp.toLp 2 ![0, 1] : E2)⟫ = 0
      rw [toLp2_inner]; ring)]
  obtain ⟨hS, huniq⟩ := prop_geom4_nonacute e hli finrank_E2 hge
  let A : E2 := planarBisector e hli
  have hA : A ∈ interior (hyperangleCone e hli finrank_E2 : Set E2) := by
    rw [mem_interior_hyperangleCone_iff_abs_inner_lt e hli finrank_E2]
    dsimp [A]; rw [inner_planarOrthBisector_planarBisector, inner_planarBisector_self, abs_zero,
      mul_one]
    exact div_pos (sin_half_angle_pos e hli) (cos_half_angle_pos e hli)
  exact ⟨e, hli, A, hge, hA, hS, huniq A hA⟩

/-- Concrete acute witness in `EuclideanSpace ℝ (Fin 2)`: the rays $(2, 1)$ and $(2, -1)$ form an
acute angle $\alpha = \arccos(3/5) < \pi / 2$ and simultaneously realize all three subregions of
`prop_geom4_acute` ($K \setminus \{0\}$, $\mathrm{int}(T) \setminus K$, and
$\partial T \setminus \{0\}$). -/
theorem witness_planarCone_acute :
    ∃ (e : Fin 2 → E2) (hli : LinearIndependent ℝ e) (A_in A_gap A_fr : E2),
      InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2 ∧
      A_in ∈ (hyperangleCone e hli finrank_E2 : Set E2) \ {0} ∧
      A_gap ∈ interior (planarEnlargedCone e hli : Set E2) \
        (hyperangleCone e hli finrank_E2 : Set E2) ∧
      A_fr ∈ frontier (planarEnlargedCone e hli : Set E2) \ {0} ∧
      stationaryPointSet (hyperangleCone e hli finrank_E2) =
        (planarEnlargedCone e hli : Set E2) \ {0} ∧
      (∃ b : E2,
        {b' : E2 | IsStationaryHyperplane (hyperangleCone e hli finrank_E2) A_in b'} = {b} ∧
        IsMinOn (Convex.coneSectionVolume (hyperangleCone e hli finrank_E2))
          (admissibleVectors (hyperangleCone e hli finrank_E2) A_in) b ∧
        ∀ b' ∈ admissibleVectors (hyperangleCone e hli finrank_E2) A_in, b' ≠ b →
          Convex.coneSectionVolume (hyperangleCone e hli finrank_E2) b <
            Convex.coneSectionVolume (hyperangleCone e hli finrank_E2) b') ∧
      (∃ b_min b_max : E2, b_min ≠ b_max ∧
        {b : E2 | IsStationaryHyperplane (hyperangleCone e hli finrank_E2) A_gap b} =
          {b_min, b_max} ∧
        IsLocalMinOn (Convex.coneSectionVolume (hyperangleCone e hli finrank_E2))
          (admissibleVectors (hyperangleCone e hli finrank_E2) A_gap) b_min ∧
        IsLocalMaxOn (Convex.coneSectionVolume (hyperangleCone e hli finrank_E2))
          (admissibleVectors (hyperangleCone e hli finrank_E2) A_gap) b_max) ∧
      (∃ b : E2,
        {b' : E2 | IsStationaryHyperplane (hyperangleCone e hli finrank_E2) A_fr b'} = {b} ∧
        ¬ IsLocalExtrOn (Convex.coneSectionVolume (hyperangleCone e hli finrank_E2))
          (admissibleVectors (hyperangleCone e hli finrank_E2) A_fr) b) := by
  let e : Fin 2 → E2 := ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![2, -1]]
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : E2 ↦ v.ofLp 0) hc
    have h1 := congrArg (fun v : E2 ↦ v.ofLp 1) hc
    simp [e, Fin.sum_univ_two] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  have hacute : InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2 := by
    have hinner : 0 < ⟪e 0, e 1⟫ := by
      change 0 < ⟪(WithLp.toLp 2 ![2, 1] : E2), (WithLp.toLp 2 ![2, -1] : E2)⟫
      rw [toLp2_inner]; norm_num
    have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle (e 0) (e 1)) := by
      rw [InnerProductGeometry.cos_angle]
      exact div_pos hinner (mul_pos (norm_pos_iff.mpr (hli.ne_zero 0))
        (norm_pos_iff.mpr (hli.ne_zero 1)))
    by_contra hge
    push Not at hge
    have hcos_le : Real.cos (InnerProductGeometry.angle (e 0) (e 1)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge
        ((InnerProductGeometry.angle_le_pi _ _).trans (by linarith [Real.pi_pos]))
    linarith
  set α := InnerProductGeometry.angle (e 0) (e 1)
  set t₀ := Real.sin (α / 2) / Real.cos (α / 2)
  set t₁ := Real.tan (planarSectorHalfAngle α)
  have ht₀_pos : 0 < t₀ := div_pos (sin_half_angle_pos e hli) (cos_half_angle_pos e hli)
  have ht_lt : t₀ < t₁ := by
    rw [show t₀ = Real.tan (α / 2) from (Real.tan_eq_sin_div_cos _).symm]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
      (half_pos (angle_pos_of_linearIndependent e hli)).le
      (planarSectorHalfAngle_lt_pi_div_two α)
      (half_angle_lt_planarSectorHalfAngle (angle_pos_of_linearIndependent e hli) hacute)
  let A_in : E2 := planarBisector e hli
  let A_gap : E2 := planarBisector e hli + ((t₀ + t₁) / 2) • planarOrthBisector e hli
  let A_fr : E2 := planarBisector e hli + t₁ • planarOrthBisector e hli
  have hA_in : A_in ∈ (hyperangleCone e hli finrank_E2 : Set E2) \ {0} := by
    refine ⟨?_, planarBisector_ne_zero e hli⟩
    rw [SetLike.mem_coe, mem_hyperangleCone_iff_abs_inner_le e hli finrank_E2]
    dsimp [A_in]; rw [inner_planarOrthBisector_planarBisector, inner_planarBisector_self, abs_zero,
      mul_one]
    exact ht₀_pos.le
  have hA_gap : A_gap ∈ interior (planarEnlargedCone e hli : Set E2) \
      (hyperangleCone e hli finrank_E2 : Set E2) := by
    have hX : ⟪planarBisector e hli, A_gap⟫ = 1 := by
      simp [A_gap, inner_add_right, real_inner_smul_right]
    have hY : ⟪planarOrthBisector e hli, A_gap⟫ = (t₀ + t₁) / 2 := by
      simp [A_gap, inner_add_right, real_inner_smul_right]
    refine ⟨?_, ?_⟩
    · rw [mem_interior_planarEnlargedCone_iff_abs_inner_lt e hli finrank_E2, hX, hY, mul_one,
        abs_of_pos (by linarith)]
      linarith
    · rw [SetLike.mem_coe, mem_hyperangleCone_iff_abs_inner_le e hli finrank_E2, hX, hY, mul_one,
        abs_of_pos (by linarith)]
      linarith
  have hA_fr : A_fr ∈ frontier (planarEnlargedCone e hli : Set E2) \ {0} := by
    have hX : ⟪planarBisector e hli, A_fr⟫ = 1 := by
      simp [A_fr, inner_add_right, real_inner_smul_right]
    have hY : ⟪planarOrthBisector e hli, A_fr⟫ = t₁ := by
      simp [A_fr, inner_add_right, real_inner_smul_right]
    refine ⟨?_, fun h0 ↦ by rw [h0, inner_zero_right] at hX; exact one_ne_zero hX.symm⟩
    rw [mem_frontier_planarEnlargedCone_iff_abs_inner_eq e hli finrank_E2, hX, hY, mul_one,
      abs_of_pos (ht₀_pos.trans ht_lt)]
  obtain ⟨_, hS, h_in, h_gap, h_fr⟩ := prop_geom4_acute e hli finrank_E2 hacute
  obtain ⟨b_min, b_max, hne, hset, hmin, hmax⟩ := h_gap A_gap hA_gap
  exact ⟨e, hli, A_in, A_gap, A_fr, hacute, hA_in, hA_gap, hA_fr, hS,
    h_in A_in hA_in, ⟨b_min, b_max, hne, hset, hmin.1, hmax.1⟩, h_fr A_fr hA_fr⟩

end PlanarWitnesses

end Papers.arxiv_2502_19381
