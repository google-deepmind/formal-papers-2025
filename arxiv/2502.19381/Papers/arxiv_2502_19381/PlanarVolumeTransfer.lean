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
public import Papers.arxiv_2502_19381.PlanarMobiusRatio

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Coordinate Transfer and Local Extremality Criteria for Planar Cones

Coordinate homeomorphism transfer and calculus criteria translating 1-dimensional monotonicity and
sign changes of the squared cross-section length `planarVolSq e hli A r` into global minimality,
strict local minimality/maximality, and saddle (non-extremality) behavior of
`Convex.coneSectionVolume (hyperangleCone e hli hdim)` on `admissibleVectors`.

## Main declarations

* `planarRatioCoord`: ratio coordinate $\langle b, u_1 \rangle / \langle b, u_0 \rangle$ on
  admissible normals.
* `planarVolSq`: rational squared cross-section length along the admissible curve
  $r \mapsto b_A(r)$.
* `strictLocalMin_of_ratio_sign_change`, `strictLocalMax_of_ratio_sign_change`,
  `strictGlobalMin_of_unique_sign_change`: local and global extremum transfer from sign changes of
  $X f_\alpha(r) - Y$.
* `not_isLocalExtrOn_of_ratio_lt_near`, `not_isLocalExtrOn_of_ratio_gt_near`: saddle
  non-extremality transfer when $X f_\alpha(r) - Y$ maintains strict constant sign on a punctured
  neighborhood of $r_0$.

## Source correspondence

* Section 2, Proposition 4 (`\label{geom4}`, `cone.tex`, lines
  265–287, `arXiv:2502.19381v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_19381

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

section PlanarTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unitized-ray ratio coordinate $\langle b, \|e_1\|^{-1} e_1 \rangle /
\langle b, \|e_0\|^{-1} e_0 \rangle$. -/
noncomputable def planarRatioCoord (e : Fin 2 → E) (b : E) : ℝ :=
  ⟪b, ‖e 1‖⁻¹ • e 1⟫ / ⟪b, ‖e 0‖⁻¹ • e 0⟫

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `planarRatioCoord`. -/
lemma planarRatioCoord_def (e : Fin 2 → E) (b : E) :
    planarRatioCoord e b = ⟪b, ‖e 1‖⁻¹ • e 1⟫ / ⟪b, ‖e 0‖⁻¹ • e 0⟫ := by rfl

/-- Left-inverse property `planarRatioCoord e (planarAdmissibleVec e hli A r) = r` when `r > 0`
and `0 < planarUnitRayCoord e hli A r`. -/
lemma planarRatioCoord_planarAdmissibleVec (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) {A : E} {r : ℝ} (hr : 0 < r)
    (hd : 0 < planarUnitRayCoord e hli A r) :
    planarRatioCoord e (planarAdmissibleVec e hli A r) = r := by
  have hadm := (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r).mpr ⟨hr, hd⟩
  have h1 : ⟪planarBisector e hli, planarAdmissibleVec e hli A r⟫ =
      (1 + r) / (2 * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        planarUnitRayCoord e hli A r) := by
    simp [planarAdmissibleVec_def, inner_add_right, real_inner_smul_right]
  have h2 : ⟪planarOrthBisector e hli, planarAdmissibleVec e hli A r⟫ =
      (1 - r) / (2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        planarUnitRayCoord e hli A r) := by
    simp [planarAdmissibleVec_def, inner_add_right, real_inner_smul_right]
  have hp : ⟪planarAdmissibleVec e hli A r, ‖e 0‖⁻¹ • e 0⟫ =
      (planarUnitRayCoord e hli A r)⁻¹ := by
    rw [unitize_zero_eq_cos_smul_add_sin_smul e hli, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm (planarBisector e hli) _,
      real_inner_comm (planarOrthBisector e hli) _, h1, h2]
    have hc := (cos_half_angle_pos e hli).ne'
    have hs := (sin_half_angle_pos e hli).ne'
    field_simp [hc, hs, hd.ne']; ring
  have hq : ⟪planarAdmissibleVec e hli A r, ‖e 1‖⁻¹ • e 1⟫ =
      r * (planarUnitRayCoord e hli A r)⁻¹ := by
    rw [unitize_one_eq_cos_smul_sub_sin_smul e hli, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm (planarBisector e hli) _,
      real_inner_comm (planarOrthBisector e hli) _, h1, h2]
    have hc := (cos_half_angle_pos e hli).ne'
    have hs := (sin_half_angle_pos e hli).ne'
    field_simp [hc, hs, hd.ne']; ring
  rw [planarRatioCoord_def, hp, hq]; field_simp [hd.ne']

/-- Continuity of `planarRatioCoord e` at any admissible normal vector. -/
lemma continuousAt_planarRatioCoord (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) {A b : E}
    (hb : b ∈ admissibleVectors (hyperangleCone e hli hdim) A) :
    ContinuousAt (planarRatioCoord e) b := by
  have hp_pos : 0 < ⟪b, ‖e 0‖⁻¹ • e 0⟫ := by
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hli.ne_zero 0)))
      ((mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb.1 0)
  change ContinuousAt (fun t ↦ planarRatioCoord e t) b
  simp only [planarRatioCoord_def]
  exact (continuous_id.inner continuous_const).continuousAt.div
    (continuous_id.inner continuous_const).continuousAt hp_pos.ne'

omit [FiniteDimensional ℝ E] in
/-- Continuity of `planarUnitRayCoord e hli A` on `ℝ`. -/
lemma continuous_planarUnitRayCoord (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (A : E) :
    Continuous (planarUnitRayCoord e hli A) := by
  change Continuous (fun r ↦ planarUnitRayCoord e hli A r)
  simp only [planarUnitRayCoord_def]; fun_prop

omit [FiniteDimensional ℝ E] in
/-- Continuity of `planarAdmissibleVec e hli A` wherever `planarUnitRayCoord e hli A r ≠ 0`. -/
lemma continuousAt_planarAdmissibleVec (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (A : E) {r : ℝ} (hd : planarUnitRayCoord e hli A r ≠ 0) :
    ContinuousAt (planarAdmissibleVec e hli A) r := by
  have hc := (cos_half_angle_pos e hli).ne'
  have hs := (sin_half_angle_pos e hli).ne'
  have hd_cont := continuous_planarUnitRayCoord e hli A
  have h1 : ContinuousAt (fun t : ℝ ↦ (1 + t) /
      (2 * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        planarUnitRayCoord e hli A t)) r :=
    (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.mul hd_cont).continuousAt (mul_ne_zero (mul_ne_zero two_ne_zero hc) hd)
  have h2 : ContinuousAt (fun t : ℝ ↦ (1 - t) /
      (2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        planarUnitRayCoord e hli A t)) r :=
    (continuous_const.sub continuous_id).continuousAt.div
      (continuous_const.mul hd_cont).continuousAt (mul_ne_zero (mul_ne_zero two_ne_zero hs) hd)
  change ContinuousAt (fun t ↦ planarAdmissibleVec e hli A t) r
  simp only [planarAdmissibleVec_def]
  exact (h1.smul continuousAt_const).add (h2.smul continuousAt_const)

/-- Strict volume ordering in dimension 2 is equivalent to squared-volume ordering. -/
lemma coneSectionVolume_lt_iff_sq_lt [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {b₁ b₂ : E}
    (hb₁ : b₁ ∈ (hyperangleCone e hli hdim).strictDualCone)
    (hb₂ : b₂ ∈ (hyperangleCone e hli hdim).strictDualCone) :
    Convex.coneSectionVolume (hyperangleCone e hli hdim) b₁ <
        Convex.coneSectionVolume (hyperangleCone e hli hdim) b₂ ↔
      Convex.coneSectionVolume (hyperangleCone e hli hdim) b₁ ^ 2 <
        Convex.coneSectionVolume (hyperangleCone e hli hdim) b₂ ^ 2 := by
  have h1 : 0 ≤ Convex.coneSectionVolume (hyperangleCone e hli hdim) b₁ := by
    rw [coneSectionVolume_finrank_two_eq_dist e hli hdim hb₁]; exact dist_nonneg
  have h2 : 0 ≤ Convex.coneSectionVolume (hyperangleCone e hli hdim) b₂ := by
    rw [coneSectionVolume_finrank_two_eq_dist e hli hdim hb₂]; exact dist_nonneg
  exact ⟨fun h ↦ pow_lt_pow_left₀ h h1 (by norm_num),
    fun h ↦ (abs_lt_of_sq_lt_sq' h h2).2⟩

/-- Squared cross-section length along the admissible curve $r \mapsto b_A(r)$. -/
noncomputable def planarVolSq (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (A : E)
    (r : ℝ) : ℝ :=
  let α := InnerProductGeometry.angle (e 0) (e 1)
  let c := Real.cos (α / 2)
  let s := Real.sin (α / 2)
  planarUnitRayCoord e hli A r ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / r ^ 2

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `planarVolSq`. -/
lemma planarVolSq_def (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (A : E) (r : ℝ) :
    planarVolSq e hli A r =
      planarUnitRayCoord e hli A r ^ 2 *
        (r ^ 2 - 2 * (Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2 -
          Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2) * r + 1) / r ^ 2 := by
  rfl

omit [FiniteDimensional ℝ E] in
/-- Strict monotonicity of `planarVolSq` on `[a, b]` when `Y < X * planarRatioFn α t` on
`(a, b)`. -/
lemma planarVolSq_strictMonoOn_of_ratio_gt (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (A : E) {a b : ℝ} (ha : 0 < a)
    (hd : ∀ t ∈ Ioo a b, 0 < planarUnitRayCoord e hli A t)
    (hpos : ∀ t ∈ Ioo a b,
      ⟪planarOrthBisector e hli, A⟫ <
        ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t) :
    StrictMonoOn (planarVolSq e hli A) (Icc a b) := by
  have hs := sin_half_angle_pos e hli
  have hcont : ContinuousOn (planarVolSq e hli A) (Icc a b) := fun t ht ↦ by
    change ContinuousWithinAt (fun s ↦ planarVolSq e hli A s) (Icc a b) t
    simpa only [planarVolSq_def] using
      (hasDerivAt_volumeSq_planarAdmissibleVec e hli A (by linarith [ht.1])
        (by linarith [ht.1])).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hcont
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      change HasDerivWithinAt (fun s ↦ planarVolSq e hli A s) _ (interior (Icc a b)) t
      simpa only [planarVolSq_def] using
        (hasDerivAt_volumeSq_planarAdmissibleVec e hli A (by linarith [ht.1])
          (by linarith [ht.1])).hasDerivWithinAt) ?_
  intro t ht; rw [interior_Icc] at ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have hd_t : 0 < planarUnitRayCoord e hli A t := hd t ht
  have hqc : 0 < t ^ 2 - 2 * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2 * t + 1 :=
    quad_cos_pos_of_pos e hli
  have hdiff : 0 < ⟪planarBisector e hli, A⟫ *
      planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t -
      ⟪planarOrthBisector e hli, A⟫ := sub_pos.mpr (hpos t ht)
  positivity

omit [FiniteDimensional ℝ E] in
/-- Strict antitonicity of `planarVolSq` on `[a, b]` when `X * planarRatioFn α t < Y` on
`(a, b)`. -/
lemma planarVolSq_strictAntiOn_of_ratio_lt (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (A : E) {a b : ℝ} (ha : 0 < a)
    (hd : ∀ t ∈ Ioo a b, 0 < planarUnitRayCoord e hli A t)
    (hneg : ∀ t ∈ Ioo a b,
      ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t <
        ⟪planarOrthBisector e hli, A⟫) :
    StrictAntiOn (planarVolSq e hli A) (Icc a b) := by
  have hs := sin_half_angle_pos e hli
  have hcont : ContinuousOn (planarVolSq e hli A) (Icc a b) := fun t ht ↦ by
    change ContinuousWithinAt (fun s ↦ planarVolSq e hli A s) (Icc a b) t
    simpa only [planarVolSq_def] using
      (hasDerivAt_volumeSq_planarAdmissibleVec e hli A (by linarith [ht.1])
        (by linarith [ht.1])).continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hcont
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      change HasDerivWithinAt (fun s ↦ planarVolSq e hli A s) _ (interior (Icc a b)) t
      simpa only [planarVolSq_def] using
        (hasDerivAt_volumeSq_planarAdmissibleVec e hli A (by linarith [ht.1])
          (by linarith [ht.1])).hasDerivWithinAt) ?_
  intro t ht; rw [interior_Icc] at ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have hd_t : 0 < planarUnitRayCoord e hli A t := hd t ht
  have hqc : 0 < t ^ 2 - 2 * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2 * t + 1 :=
    quad_cos_pos_of_pos e hli
  have hQ_pos : 0 < planarUnitRayCoord e hli A t * (t + 1) *
      (t ^ 2 - 2 * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2 * t + 1) /
      (Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) * t ^ 3) := by positivity
  exact mul_neg_of_pos_of_neg hQ_pos (sub_neg.mpr (hneg t ht))

private lemma strictLocalMin_of_planarVolSq_localMin [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A : E}
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < planarUnitRayCoord e hli A r₀) (hδ : 0 < δ)
    (hvol : ∀ r, |r - r₀| < δ → 0 < r → 0 < planarUnitRayCoord e hli A r → r ≠ r₀ →
      planarVolSq e hli A r₀ < planarVolSq e hli A r) :
    let K := hyperangleCone e hli hdim
    let b₀ := planarAdmissibleVec e hli A r₀
    IsLocalMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ ∧
      ∃ ρ > 0, ∀ b ∈ admissibleVectors K A, b ∈ Metric.ball b₀ ρ → b ≠ b₀ →
        Convex.coneSectionVolume K b₀ < Convex.coneSectionVolume K b := by
  intro K b₀
  have hb₀ : b₀ ∈ admissibleVectors K A :=
    (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₀).mpr ⟨hr₀, hd₀⟩
  have hr₀_eq : planarRatioCoord e b₀ = r₀ :=
    planarRatioCoord_planarAdmissibleVec e hli hdim hr₀ hd₀
  have hcont := continuousAt_planarRatioCoord e hli hdim hb₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  have hstrict : ∀ b ∈ admissibleVectors K A, b ∈ Metric.ball b₀ ρ → b ≠ b₀ →
      Convex.coneSectionVolume K b₀ < Convex.coneSectionVolume K b := by
    intro b hb hbm hne
    obtain ⟨hr, hd, hbeq⟩ := eq_planarAdmissibleVec_of_mem_admissibleVectors e hli hdim hb
    rw [← planarRatioCoord_def e b] at hr hd hbeq
    set r := planarRatioCoord e b
    have hdist : |r - r₀| < δ := by
      simpa [Real.dist_eq, hr₀_eq] using hball hbm
    have hr_ne : r ≠ r₀ := fun heq ↦ hne (by rw [hbeq]; exact congrArg _ heq)
    have hlt := hvol r hdist hr hd hr_ne
    rw [coneSectionVolume_lt_iff_sq_lt e hli hdim hb₀.1 hb.1, hbeq]
    rw [coneSectionVolume_sq_planarAdmissibleVec e hli hdim A hr₀ hd₀,
      coneSectionVolume_sq_planarAdmissibleVec e hli hdim A hr hd]
    simpa only [planarVolSq_def] using hlt
  refine ⟨?_, ρ, hρ, hstrict⟩
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem]
  refine ⟨admissibleVectors K A ∩ Metric.ball b₀ ρ,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds b₀ hρ), fun b ⟨hb, hbm⟩ ↦ ?_⟩
  rcases eq_or_ne b b₀ with rfl | hne
  · exact le_rfl
  · exact (hstrict b hb hbm hne).le

private lemma strictLocalMax_of_planarVolSq_localMax [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A : E}
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < planarUnitRayCoord e hli A r₀) (hδ : 0 < δ)
    (hvol : ∀ r, |r - r₀| < δ → 0 < r → 0 < planarUnitRayCoord e hli A r → r ≠ r₀ →
      planarVolSq e hli A r < planarVolSq e hli A r₀) :
    let K := hyperangleCone e hli hdim
    let b₀ := planarAdmissibleVec e hli A r₀
    IsLocalMaxOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ ∧
      ∃ ρ > 0, ∀ b ∈ admissibleVectors K A, b ∈ Metric.ball b₀ ρ → b ≠ b₀ →
        Convex.coneSectionVolume K b < Convex.coneSectionVolume K b₀ := by
  intro K b₀
  have hb₀ : b₀ ∈ admissibleVectors K A :=
    (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₀).mpr ⟨hr₀, hd₀⟩
  have hr₀_eq : planarRatioCoord e b₀ = r₀ :=
    planarRatioCoord_planarAdmissibleVec e hli hdim hr₀ hd₀
  have hcont := continuousAt_planarRatioCoord e hli hdim hb₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  have hstrict : ∀ b ∈ admissibleVectors K A, b ∈ Metric.ball b₀ ρ → b ≠ b₀ →
      Convex.coneSectionVolume K b < Convex.coneSectionVolume K b₀ := by
    intro b hb hbm hne
    obtain ⟨hr, hd, hbeq⟩ := eq_planarAdmissibleVec_of_mem_admissibleVectors e hli hdim hb
    rw [← planarRatioCoord_def e b] at hr hd hbeq
    set r := planarRatioCoord e b
    have hdist : |r - r₀| < δ := by
      simpa [Real.dist_eq, hr₀_eq] using hball hbm
    have hr_ne : r ≠ r₀ := fun heq ↦ hne (by rw [hbeq]; exact congrArg _ heq)
    have hlt := hvol r hdist hr hd hr_ne
    rw [coneSectionVolume_lt_iff_sq_lt e hli hdim hb.1 hb₀.1, hbeq]
    rw [coneSectionVolume_sq_planarAdmissibleVec e hli hdim A hr hd,
      coneSectionVolume_sq_planarAdmissibleVec e hli hdim A hr₀ hd₀]
    simpa only [planarVolSq_def] using hlt
  refine ⟨?_, ρ, hρ, hstrict⟩
  rw [IsLocalMaxOn, IsMaxFilter, Filter.eventually_iff_exists_mem]
  refine ⟨admissibleVectors K A ∩ Metric.ball b₀ ρ,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds b₀ hρ), fun b ⟨hb, hbm⟩ ↦ ?_⟩
  rcases eq_or_ne b b₀ with rfl | hne
  · exact le_rfl
  · exact (hstrict b hb hbm hne).le

/-- Strict local minimizer criterion for `planarAdmissibleVec e hli A r₀` from a strict
negative-to-positive sign change of $X f_\alpha(t) - Y$ across $r_0 \in (a, b)$. -/
theorem strictLocalMin_of_ratio_sign_change [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A : E}
    {r₀ a b : ℝ} (ha : 0 < a) (har₀ : a < r₀) (hr₀b : r₀ < b)
    (hd₀ : 0 < planarUnitRayCoord e hli A r₀)
    (hlt_L : ∀ t ∈ Ioo a r₀,
      ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t <
        ⟪planarOrthBisector e hli, A⟫)
    (hgt_R : ∀ t ∈ Ioo r₀ b,
      ⟪planarOrthBisector e hli, A⟫ <
        ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t) :
    let K := hyperangleCone e hli hdim
    let b₀ := planarAdmissibleVec e hli A r₀
    IsLocalMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ ∧
      ∃ ρ > 0, ∀ x ∈ admissibleVectors K A, x ∈ Metric.ball b₀ ρ → x ≠ b₀ →
        Convex.coneSectionVolume K b₀ < Convex.coneSectionVolume K x := by
  have hopen : IsOpen {t : ℝ | 0 < planarUnitRayCoord e hli A t} :=
    isOpen_lt continuous_const (continuous_planarUnitRayCoord e hli A)
  obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hopen r₀ hd₀
  let δ := min (min (r₀ - a) (b - r₀)) η
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr har₀) (sub_pos.mpr hr₀b)) hη
  have hhd : ∀ t, |t - r₀| < δ → 0 < planarUnitRayCoord e hli A t := fun t ht ↦
    hη_sub (by simpa [Metric.mem_ball, Real.dist_eq] using ht.trans_le (min_le_right _ _))
  refine strictLocalMin_of_planarVolSq_localMin e hli hdim (ha.trans har₀) hd₀ hδ ?_
  intro r hr_dist hr_pos _ hr_ne
  have hr_gt_a : a < r := by
    have := (abs_lt.mp hr_dist).1
    linarith [(min_le_left _ η).trans (min_le_left (r₀ - a) (b - r₀))]
  have hr_lt_b : r < b := by
    have := (abs_lt.mp hr_dist).2
    linarith [(min_le_left _ η).trans (min_le_right (r₀ - a) (b - r₀))]
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · have hanti := planarVolSq_strictAntiOn_of_ratio_lt e hli A hr_pos
      (fun t ht ↦ hhd t (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, (abs_lt.mp hr_dist).1]))
      (fun t ht ↦ hlt_L t ⟨hr_gt_a.trans ht.1, ht.2⟩)
    exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hmono := planarVolSq_strictMonoOn_of_ratio_gt e hli A (ha.trans har₀)
      (fun t ht ↦ hhd t (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, (abs_lt.mp hr_dist).2]))
      (fun t ht ↦ hgt_R t ⟨ht.1, ht.2.trans hr_lt_b⟩)
    exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- Strict local maximizer criterion for `planarAdmissibleVec e hli A r₀` from a strict
positive-to-negative sign change of $X f_\alpha(t) - Y$ across $r_0 \in (a, b)$. -/
theorem strictLocalMax_of_ratio_sign_change [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A : E}
    {r₀ a b : ℝ} (ha : 0 < a) (har₀ : a < r₀) (hr₀b : r₀ < b)
    (hd₀ : 0 < planarUnitRayCoord e hli A r₀)
    (hgt_L : ∀ t ∈ Ioo a r₀,
      ⟪planarOrthBisector e hli, A⟫ <
        ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t)
    (hlt_R : ∀ t ∈ Ioo r₀ b,
      ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t <
        ⟪planarOrthBisector e hli, A⟫) :
    let K := hyperangleCone e hli hdim
    let b₀ := planarAdmissibleVec e hli A r₀
    IsLocalMaxOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ ∧
      ∃ ρ > 0, ∀ x ∈ admissibleVectors K A, x ∈ Metric.ball b₀ ρ → x ≠ b₀ →
        Convex.coneSectionVolume K x < Convex.coneSectionVolume K b₀ := by
  have hopen : IsOpen {t : ℝ | 0 < planarUnitRayCoord e hli A t} :=
    isOpen_lt continuous_const (continuous_planarUnitRayCoord e hli A)
  obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hopen r₀ hd₀
  let δ := min (min (r₀ - a) (b - r₀)) η
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr har₀) (sub_pos.mpr hr₀b)) hη
  have hhd : ∀ t, |t - r₀| < δ → 0 < planarUnitRayCoord e hli A t := fun t ht ↦
    hη_sub (by simpa [Metric.mem_ball, Real.dist_eq] using ht.trans_le (min_le_right _ _))
  refine strictLocalMax_of_planarVolSq_localMax e hli hdim (ha.trans har₀) hd₀ hδ ?_
  intro r hr_dist hr_pos _ hr_ne
  have hr_gt_a : a < r := by
    have := (abs_lt.mp hr_dist).1
    linarith [(min_le_left _ η).trans (min_le_left (r₀ - a) (b - r₀))]
  have hr_lt_b : r < b := by
    have := (abs_lt.mp hr_dist).2
    linarith [(min_le_left _ η).trans (min_le_right (r₀ - a) (b - r₀))]
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · have hmono := planarVolSq_strictMonoOn_of_ratio_gt e hli A hr_pos
      (fun t ht ↦ hhd t (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, (abs_lt.mp hr_dist).1]))
      (fun t ht ↦ hgt_L t ⟨hr_gt_a.trans ht.1, ht.2⟩)
    exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hanti := planarVolSq_strictAntiOn_of_ratio_lt e hli A (ha.trans har₀)
      (fun t ht ↦ hhd t (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, (abs_lt.mp hr_dist).2]))
      (fun t ht ↦ hlt_R t ⟨ht.1, ht.2.trans hr_lt_b⟩)
    exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

private lemma not_isLocalExtrOn_of_planarVolSq_strictMono_or_anti [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A : E}
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < planarUnitRayCoord e hli A r₀) (hδ : 0 < δ)
    (hnear : ∀ t, |t - r₀| < δ → 0 < t ∧ 0 < planarUnitRayCoord e hli A t)
    (hside : (∀ t ∈ Ioo (r₀ - δ) r₀, planarVolSq e hli A t < planarVolSq e hli A r₀) ∧
        (∀ t ∈ Ioo r₀ (r₀ + δ), planarVolSq e hli A r₀ < planarVolSq e hli A t) ∨
      (∀ t ∈ Ioo (r₀ - δ) r₀, planarVolSq e hli A r₀ < planarVolSq e hli A t) ∧
        (∀ t ∈ Ioo r₀ (r₀ + δ), planarVolSq e hli A t < planarVolSq e hli A r₀)) :
    let K := hyperangleCone e hli hdim
    ¬ IsLocalExtrOn (Convex.coneSectionVolume K) (admissibleVectors K A)
      (planarAdmissibleVec e hli A r₀) := by
  intro K hextr
  set b₀ := planarAdmissibleVec e hli A r₀
  have hcont := continuousAt_planarAdmissibleVec e hli A hd₀.ne'
  have hlt_side : ∀ {t : ℝ}, |t - r₀| < δ →
      (planarVolSq e hli A t < planarVolSq e hli A r₀ →
        Convex.coneSectionVolume K (planarAdmissibleVec e hli A t) <
          Convex.coneSectionVolume K b₀) ∧
      (planarVolSq e hli A r₀ < planarVolSq e hli A t →
        Convex.coneSectionVolume K b₀ <
          Convex.coneSectionVolume K (planarAdmissibleVec e hli A t)) := by
    intro t ht
    obtain ⟨ht_pos, hdt_pos⟩ := hnear t ht
    have hbt := (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A t).mpr ⟨ht_pos, hdt_pos⟩
    have hb₀ := (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₀).mpr ⟨hr₀, hd₀⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [coneSectionVolume_lt_iff_sq_lt e hli hdim hbt.1 hb₀.1,
        coneSectionVolume_sq_planarAdmissibleVec e hli hdim A ht_pos hdt_pos,
        coneSectionVolume_sq_planarAdmissibleVec e hli hdim A hr₀ hd₀]
      simpa only [planarVolSq_def] using h
    · rw [coneSectionVolume_lt_iff_sq_lt e hli hdim hb₀.1 hbt.1,
        coneSectionVolume_sq_planarAdmissibleVec e hli hdim A hr₀ hd₀,
        coneSectionVolume_sq_planarAdmissibleVec e hli hdim A ht_pos hdt_pos]
      simpa only [planarVolSq_def] using h
  refine hextr.elim (fun hmin ↦ ?_) (fun hmax ↦ ?_)
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hmin
    obtain ⟨η, hη, hη_map⟩ := Metric.continuousAt_iff.mp hcont ρ hρ
    let ε := min (δ / 2) (η / 2)
    have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hη)
    have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hε_lt_η : ε < η := (min_le_right _ _).trans_lt (half_lt_self hη)
    rcases hside with ⟨hL, _⟩ | ⟨_, hR⟩
    · have ht_abs : |(r₀ - ε) - r₀| < δ := by simpa [abs_of_pos hε] using hε_lt_δ
      have hbt_adm := (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A (r₀ - ε)).mpr
        (hnear _ ht_abs)
      have hbt_ball : planarAdmissibleVec e hli A (r₀ - ε) ∈ Metric.ball b₀ ρ :=
        hη_map (by simpa [Real.dist_eq, abs_of_pos hε] using hε_lt_η)
      have hle := hball hbt_ball hbt_adm
      have hlt := (hlt_side ht_abs).1 (hL (r₀ - ε) ⟨by linarith, by linarith⟩)
      linarith
    · have ht_abs : |(r₀ + ε) - r₀| < δ := by simpa [abs_of_pos hε] using hε_lt_δ
      have hbt_adm := (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A (r₀ + ε)).mpr
        (hnear _ ht_abs)
      have hbt_ball : planarAdmissibleVec e hli A (r₀ + ε) ∈ Metric.ball b₀ ρ :=
        hη_map (by simpa [Real.dist_eq, abs_of_pos hε] using hε_lt_η)
      have hle := hball hbt_ball hbt_adm
      have hlt := (hlt_side ht_abs).1 (hR (r₀ + ε) ⟨by linarith, by linarith⟩)
      linarith
  · rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hmax
    obtain ⟨η, hη, hη_map⟩ := Metric.continuousAt_iff.mp hcont ρ hρ
    let ε := min (δ / 2) (η / 2)
    have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hη)
    have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hε_lt_η : ε < η := (min_le_right _ _).trans_lt (half_lt_self hη)
    rcases hside with ⟨_, hR⟩ | ⟨hL, _⟩
    · have ht_abs : |(r₀ + ε) - r₀| < δ := by simpa [abs_of_pos hε] using hε_lt_δ
      have hbt_adm := (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A (r₀ + ε)).mpr
        (hnear _ ht_abs)
      have hbt_ball : planarAdmissibleVec e hli A (r₀ + ε) ∈ Metric.ball b₀ ρ :=
        hη_map (by simpa [Real.dist_eq, abs_of_pos hε] using hε_lt_η)
      have hle := hball hbt_ball hbt_adm
      have hlt := (hlt_side ht_abs).2 (hR (r₀ + ε) ⟨by linarith, by linarith⟩)
      linarith
    · have ht_abs : |(r₀ - ε) - r₀| < δ := by simpa [abs_of_pos hε] using hε_lt_δ
      have hbt_adm := (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A (r₀ - ε)).mpr
        (hnear _ ht_abs)
      have hbt_ball : planarAdmissibleVec e hli A (r₀ - ε) ∈ Metric.ball b₀ ρ :=
        hη_map (by simpa [Real.dist_eq, abs_of_pos hε] using hε_lt_η)
      have hle := hball hbt_ball hbt_adm
      have hlt := (hlt_side ht_abs).2 (hL (r₀ - ε) ⟨by linarith, by linarith⟩)
      linarith

/-- Saddle criterion when `X * planarRatioFn α t < Y` holds on a punctured neighborhood of `r₀`. -/
theorem not_isLocalExtrOn_of_ratio_lt_near [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A : E}
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < planarUnitRayCoord e hli A r₀) (hδ : 0 < δ)
    (hnear : ∀ t, |t - r₀| < δ → 0 < t ∧ 0 < planarUnitRayCoord e hli A t)
    (hrat_lt : ∀ t, |t - r₀| < δ → t ≠ r₀ →
      ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t <
        ⟪planarOrthBisector e hli, A⟫) :
    let K := hyperangleCone e hli hdim
    ¬ IsLocalExtrOn (Convex.coneSectionVolume K) (admissibleVectors K A)
      (planarAdmissibleVec e hli A r₀) := by
  refine not_isLocalExtrOn_of_planarVolSq_strictMono_or_anti e hli hdim hr₀ hd₀ hδ hnear
    (Or.inr ⟨?_, ?_⟩)
  · intro t ht
    have ht_abs : |t - r₀| < δ := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hanti := planarVolSq_strictAntiOn_of_ratio_lt e hli A (b := r₀) (hnear t ht_abs).1
      (fun s hs' ↦ (hnear s (by rw [abs_lt]; constructor <;> linarith [hs'.1, hs'.2, ht.1])).2)
      (fun s hs' ↦ hrat_lt s (by rw [abs_lt]; constructor <;> linarith [hs'.1, hs'.2, ht.1])
        hs'.2.ne)
    exact hanti ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
  · intro t ht
    have hanti := planarVolSq_strictAntiOn_of_ratio_lt e hli A (b := t) hr₀
      (fun s hs' ↦ (hnear s (by rw [abs_lt]; constructor <;> linarith [hs'.1, hs'.2, ht.2])).2)
      (fun s hs' ↦ hrat_lt s (by rw [abs_lt]; constructor <;> linarith [hs'.1, hs'.2, ht.2])
        hs'.1.ne')
    exact hanti ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1

/-- Saddle criterion when `Y < X * planarRatioFn α t` holds on a punctured neighborhood of `r₀`. -/
theorem not_isLocalExtrOn_of_ratio_gt_near [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A : E}
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < planarUnitRayCoord e hli A r₀) (hδ : 0 < δ)
    (hnear : ∀ t, |t - r₀| < δ → 0 < t ∧ 0 < planarUnitRayCoord e hli A t)
    (hrat_gt : ∀ t, |t - r₀| < δ → t ≠ r₀ →
      ⟪planarOrthBisector e hli, A⟫ <
        ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t) :
    let K := hyperangleCone e hli hdim
    ¬ IsLocalExtrOn (Convex.coneSectionVolume K) (admissibleVectors K A)
      (planarAdmissibleVec e hli A r₀) := by
  refine not_isLocalExtrOn_of_planarVolSq_strictMono_or_anti e hli hdim hr₀ hd₀ hδ hnear
    (Or.inl ⟨?_, ?_⟩)
  · intro t ht
    have ht_abs : |t - r₀| < δ := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hmono := planarVolSq_strictMonoOn_of_ratio_gt e hli A (b := r₀) (hnear t ht_abs).1
      (fun s hs' ↦ (hnear s (by rw [abs_lt]; constructor <;> linarith [hs'.1, hs'.2, ht.1])).2)
      (fun s hs' ↦ hrat_gt s (by rw [abs_lt]; constructor <;> linarith [hs'.1, hs'.2, ht.1])
        hs'.2.ne)
    exact hmono ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
  · intro t ht
    have hmono := planarVolSq_strictMonoOn_of_ratio_gt e hli A (b := t) hr₀
      (fun s hs' ↦ (hnear s (by rw [abs_lt]; constructor <;> linarith [hs'.1, hs'.2, ht.2])).2)
      (fun s hs' ↦ hrat_gt s (by rw [abs_lt]; constructor <;> linarith [hs'.1, hs'.2, ht.2])
        hs'.1.ne')
    exact hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1

/-- Strict global minimizer criterion for `planarAdmissibleVec e hli A r₀` from a unique sign change
of $X f_\alpha(t) - Y$ across `r₀`. -/
theorem strictGlobalMin_of_unique_sign_change [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A : E}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < planarUnitRayCoord e hli A r₀)
    (hL : ∀ t, 0 < t → t < r₀ → 0 < planarUnitRayCoord e hli A t →
      ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t <
        ⟪planarOrthBisector e hli, A⟫)
    (hR : ∀ t, r₀ < t → 0 < planarUnitRayCoord e hli A t →
      ⟪planarOrthBisector e hli, A⟫ <
        ⟪planarBisector e hli, A⟫ *
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) t) :
    let K := hyperangleCone e hli hdim
    let b₀ := planarAdmissibleVec e hli A r₀
    IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ ∧
      ∀ b ∈ admissibleVectors K A, b ≠ b₀ →
        Convex.coneSectionVolume K b₀ < Convex.coneSectionVolume K b := by
  intro K b₀
  have hb₀ : b₀ ∈ admissibleVectors K A :=
    (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r₀).mpr ⟨hr₀, hd₀⟩
  have hd_seg : ∀ r₁ r₂, 0 < planarUnitRayCoord e hli A r₁ → 0 < planarUnitRayCoord e hli A r₂ →
      ∀ t ∈ Ioo r₁ r₂, 0 < planarUnitRayCoord e hli A t := by
    intro r₁ r₂ h1 h2 t ht
    rw [planarUnitRayCoord_def] at h1 h2 ⊢
    set a₀ := (Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        ⟪planarBisector e hli, A⟫ +
      Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        ⟪planarOrthBisector e hli, A⟫) /
      (2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2))
    set a₁ := (Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        ⟪planarBisector e hli, A⟫ -
      Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        ⟪planarOrthBisector e hli, A⟫) /
      (2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
        Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2))
    have hlen : 0 < r₂ - r₁ := sub_pos.mpr (ht.1.trans ht.2)
    have hid : (r₂ - r₁) * (a₀ + a₁ * t) = (r₂ - t) * (a₀ + a₁ * r₁) + (t - r₁) * (a₀ + a₁ * r₂) :=
      by ring
    have hrhs : 0 < (r₂ - t) * (a₀ + a₁ * r₁) + (t - r₁) * (a₀ + a₁ * r₂) := by
      have : 0 < r₂ - t := sub_pos.mpr ht.2
      have : 0 < t - r₁ := sub_pos.mpr ht.1
      positivity
    exact pos_of_mul_pos_right (hid ▸ hrhs) hlen.le
  have hstrict : ∀ b ∈ admissibleVectors K A, b ≠ b₀ →
      Convex.coneSectionVolume K b₀ < Convex.coneSectionVolume K b := by
    intro b hb hne
    obtain ⟨hr, hd, hbeq⟩ := eq_planarAdmissibleVec_of_mem_admissibleVectors e hli hdim hb
    rw [← planarRatioCoord_def e b] at hr hd hbeq
    set r := planarRatioCoord e b
    have hr_ne : r ≠ r₀ := fun heq ↦ hne (by rw [hbeq]; exact congrArg _ heq)
    rw [coneSectionVolume_lt_iff_sq_lt e hli hdim hb₀.1 hb.1, hbeq,
      coneSectionVolume_sq_planarAdmissibleVec e hli hdim A hr₀ hd₀,
      coneSectionVolume_sq_planarAdmissibleVec e hli hdim A hr hd]
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · have hanti := planarVolSq_strictAntiOn_of_ratio_lt e hli A hr
        (hd_seg r r₀ hd hd₀)
        (fun t ht ↦ hL t (hr.trans ht.1) ht.2 (hd_seg r r₀ hd hd₀ t ht))
      simpa only [planarVolSq_def] using hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hmono := planarVolSq_strictMonoOn_of_ratio_gt e hli A hr₀
        (hd_seg r₀ r hd₀ hd)
        (fun t ht ↦ hR t ht.1 (hd_seg r₀ r hd₀ hd t ht))
      simpa only [planarVolSq_def] using hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  refine ⟨fun b hb ↦ ?_, hstrict⟩
  rcases eq_or_ne b b₀ with rfl | hne
  · exact le_rfl
  · exact (hstrict b hb hne).le

/-- Positivity of `⟪planarBisector e hli, A⟫` when `A ≠ 0`, `0 < k`, and
`|⟪planarOrthBisector e hli, A⟫| ≤ k * ⟪planarBisector e hli, A⟫`. -/
lemma pos_bisector_of_abs_orth_le (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) {A : E} {k : ℝ} (hA : A ≠ 0) (hk : 0 < k)
    (hle : |⟪planarOrthBisector e hli, A⟫| ≤ k * ⟪planarBisector e hli, A⟫) :
    0 < ⟪planarBisector e hli, A⟫ := by
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hle) hk) fun hX0 ↦ hA ?_
  have hY0 : ⟪planarOrthBisector e hli, A⟫ = 0 := abs_nonpos_iff.mp (by simpa [← hX0] using hle)
  rw [eq_inner_smul_planarBisector_add_planarOrthBisector e hli hdim A, ← hX0, hY0]; simp

end PlanarTransfer

end Papers.arxiv_2502_19381
