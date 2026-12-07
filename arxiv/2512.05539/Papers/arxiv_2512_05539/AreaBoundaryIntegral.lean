module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.OrientedArea
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2512_05539.BoundarySubcurves
public import Papers.arxiv_2512_05539.PriorDecomposition
public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Leaf Probability Area and Boundary Integral Reduction

Formalization of the probabilistic disk-hitting integral (Eq. (13)), 1D
boundary-jump formula, connection with `TauCeti.signedArea`, and 2D-to-1D Fubini horizontal slice
reduction from Section 3.1.2 (`prior.tex`) of Mahncke, Ott, Reining, and Wallis, *"Ideal Observer
for Segmentation of Dead Leaves Images"* (`arXiv:2512.05539v3`), proved under standard Lean axioms.

## Main declarations

* `closedBallClosed`, `leafHitEq_zero_eq_possiblePos`, `leafHitNonempty_zero_eq_nonEmptyPos`,
  `inclusionProb_eq_integral_volume_possiblePos`,
  `prob_leafHitNonempty_eq_integral_volume_nonEmptyPos`: reduction of leaf-hitting probabilities to
  radius integrals over `possiblePos` and `nonEmptyPos` (Eq. (13)).
* `arcAreaIntegrand`, `integral_arcAreaIntegrand_eq_signedArea`,
  `integral_arcAreaIntegrand_two_pi`, `boundaryJump1D`, `volume_real_eq_sum_boundaryJump1D`,
  `horiz_slice_integral_of_sphereBoundary`: 1D boundary-jump formula, `TauCeti.signedArea`
  equivalence, and general 2D Fubini slice reduction to circular arc boundary integrals.

## Source correspondence

* Section 3.1.2 (`prior.tex`): Eq. (13) (`prior.tex:432, 843-863`).
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal EuclideanGeometry InnerProductSpace Papers.arxiv_2512_05539

/-! ### Circle-disk leaf hitting and `eq:leaf prob` -/

section LeafProbabilityIntegral

/-- Closed circular disk `Metric.closedBall x r` bundled as a `TopologicalSpace.Closeds ℝ²`. -/
noncomputable def closedBallClosed (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Closeds (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.closedBall x r, Metric.isClosed_closedBall⟩

lemma closedBallClosed_def :
    closedBallClosed =
      fun (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) ↦
        (⟨Metric.closedBall x r, Metric.isClosed_closedBall⟩ :
          Closeds (EuclideanSpace ℝ (Fin 2))) := by
  rfl

@[simp, grind =]
lemma coe_closedBallClosed (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (closedBallClosed x r : Set (EuclideanSpace ℝ (Fin 2))) = Metric.closedBall x r := by
  rfl

@[simp, grind =]
lemma mem_closedBallClosed_iff {x p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    p ∈ closedBallClosed x r ↔ p ∈ Metric.closedBall x r := by
  exact Iff.rfl

/-- Translated disk hitting event matches `possiblePos` (Lemma 1, `prior.tex:454`). -/
theorem leafHitEq_zero_eq_possiblePos {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    (translateCloseds p (closedBallClosed 0 r) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (a : Set (EuclideanSpace ℝ (Fin 2))) = (v : Set (EuclideanSpace ℝ (Fin 2))) ↔
      p ∈ possiblePos a v r := by
  rw [possiblePos_eq_discreteDisk_eq hva r, Set.mem_ofPred_eq, Set.ext_iff, Finset.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_translateCloseds_iff,
    mem_closedBallClosed_iff, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm,
    mem_discreteDisk_iff]
  rw [dist_comm x p, and_comm]

/-- Translated disk non-empty hitting matches `nonEmptyPos` (`prior.tex:460`). -/
theorem leafHitNonempty_zero_eq_nonEmptyPos {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    ((translateCloseds p (closedBallClosed 0 r) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (a : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ↔
      p ∈ nonEmptyPos a r := by
  rw [mem_nonEmptyPos_iff]
  simp only [Set.Nonempty, Set.mem_inter_iff, SetLike.mem_coe, mem_translateCloseds_iff,
    mem_closedBallClosed_iff, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  refine exists_congr fun x ↦ ?_
  rw [dist_comm x p, and_comm]

private lemma edist_closedBallClosed_le {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    edist (closedBallClosed 0 r₁) (closedBallClosed 0 r₂) ≤ edist r₁ r₂ := by
  rw [Closeds.edist_eq, coe_closedBallClosed, coe_closedBallClosed]
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · intro x hx
    refine ⟨x, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hx).trans hle), ?_⟩
    simp
  · intro y hy
    by_cases hy1 : dist y 0 ≤ r₁
    · exact ⟨y, Metric.mem_closedBall.mpr hy1, by simp⟩
    · push Not at hy1
      have hynorm : 0 < ‖y‖ := by rw [← dist_zero_right y]; exact h1.trans_lt hy1
      let x : EuclideanSpace ℝ (Fin 2) := (r₁ / ‖y‖) • y
      have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
          (div_nonneg h1 hynorm.le), div_mul_cancel₀ _ hynorm.ne']
      refine ⟨x, hx_mem, ?_⟩
      have hsub : y - x = (1 - r₁ / ‖y‖) • y := by
        dsimp only [x]; rw [sub_smul, one_smul]
      have hnonneg : 0 ≤ 1 - r₁ / ‖y‖ := by
        rw [sub_nonneg, div_le_one hynorm, ← dist_zero_right y]; exact hy1.le
      rw [edist_dist, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hnonneg, sub_mul,
        one_mul, div_mul_cancel₀ _ hynorm.ne', ← dist_zero_right y, edist_comm r₁ r₂,
        edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (Metric.mem_closedBall.mp hy) r₁)

private lemma measurable_closedBallClosed :
    Measurable (fun r : ℝ ↦ closedBallClosed 0 r) := by
  have hcont_ici : ContinuousOn (fun r : ℝ ↦ closedBallClosed 0 r) (Set.Ici 0) := by
    refine EMetric.continuousOn_iff.mpr fun r₁ hr₁ ε hε ↦ ⟨ε, hε, fun r₂ hr₂ hr₁₂ ↦ ?_⟩
    rcases le_total r₁ r₂ with hle | hle
    · rw [edist_comm]
      exact (edist_closedBallClosed_le hr₁ hle).trans_lt (by rwa [edist_comm])
    · exact (edist_closedBallClosed_le hr₂ hle).trans_lt hr₁₂
  have hcont_iio : ContinuousOn (fun _ : ℝ ↦ (⊥ : Closeds (EuclideanSpace ℝ (Fin 2))))
      (Set.Ici 0)ᶜ := continuousOn_const
  have hpiece : (fun r : ℝ ↦ closedBallClosed 0 r) =
      (Set.Ici (0 : ℝ)).piecewise (fun r ↦ closedBallClosed 0 r) (fun _ ↦ ⊥) := by
    ext1 r
    by_cases hr : r ∈ Set.Ici (0 : ℝ)
    · simp [Set.piecewise_eq_of_mem, hr]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hr]
      have hlt : r < 0 := lt_of_not_ge hr
      refine SetLike.ext fun p ↦ ?_
      change p ∈ Metric.closedBall 0 r ↔ p ∈ (∅ : Set _)
      simp only [Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false, not_le]
      exact hlt.trans_le dist_nonneg
  rw [hpiece]
  exact hcont_ici.measurable_piecewise hcont_iio measurableSet_Ici

private lemma measure_leaf0_eq_lintegral_local {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {S : Set (Closeds (EuclideanSpace ℝ (Fin 2)))}
    (hS : MeasurableSet S) :
    env.measure (env.leaf 0 ⁻¹' S) * MeasureTheory.volume env.boundSet =
      ∫⁻ X, MeasureTheory.volume (env.boundSet ∩
          {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p X ∈ S})
        ∂(env.measure.map (env.shape 0)) := by
  have := env.isProb
  have hm_shape : Measurable (env.shape 0) :=
    (isConnectedRandomClosedSet_iff.mp (env.shape_connected_closed 0)).1.2
  have hpi : IndepFun (env.pos 0) (env.shape 0) env.measure :=
    env.indep_pos_shape.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hlaw : env.measure.map (fun ω ↦ (env.pos 0 ω, env.shape 0 ω)) =
      (MeasureTheory.volume[|env.boundSet]).prod (env.measure.map (env.shape 0)) := by
    rw [hpi.map_prod_eq_prod_map_map (env.pos_measurable 0).aemeasurable
      hm_shape.aemeasurable, (env.uniform_pos 0).map_eq]
  let T : Set (EuclideanSpace ℝ (Fin 2) × Closeds (EuclideanSpace ℝ (Fin 2))) :=
    (fun q ↦ translateCloseds q.1 q.2) ⁻¹' S
  have hT : MeasurableSet T := hS.preimage measurable_translateCloseds
  have hpre : env.leaf 0 ⁻¹' S = (fun ω ↦ (env.pos 0 ω, env.shape 0 ω)) ⁻¹' T := by
    ext ω; simp [T]
  have hprob_vol : IsProbabilityMeasure (MeasureTheory.volume[|env.boundSet]) :=
    cond_isProbabilityMeasure_of_finite env.volume_boundSet_pos.ne' env.volume_boundSet_ne_top
  have hm_int : Measurable (fun X : Closeds (EuclideanSpace ℝ (Fin 2)) ↦
      MeasureTheory.volume (env.boundSet ∩
        {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p X ∈ S})) := by
    have hBS : MeasurableSet ((env.boundSet ×ˢ Set.univ) ∩ T) :=
      (env.measurable_boundSet.prod MeasurableSet.univ).inter hT
    simpa [T, Set.inter_def] using measurable_measure_prodMk_right (μ := MeasureTheory.volume) hBS
  have hl : env.measure (env.leaf 0 ⁻¹' S) = (MeasureTheory.volume env.boundSet)⁻¹ *
      ∫⁻ X, MeasureTheory.volume (env.boundSet ∩
          {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p X ∈ S})
        ∂(env.measure.map (env.shape 0)) := by
    rw [hpre, ← Measure.map_apply ((env.pos_measurable 0).prodMk hm_shape) hT,
      hlaw, Measure.prod_apply_symm hT]
    have hfun : (fun X : Closeds (EuclideanSpace ℝ (Fin 2)) ↦
          (MeasureTheory.volume[|env.boundSet]) ((fun p ↦ (p, X)) ⁻¹' T)) =
        fun X ↦ (MeasureTheory.volume env.boundSet)⁻¹ *
          MeasureTheory.volume (env.boundSet ∩
            {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p X ∈ S}) := by
      ext X; rw [cond_apply env.measurable_boundSet]; rfl
    rw [hfun, lintegral_const_mul _ hm_int]
  rw [hl, mul_comm ((MeasureTheory.volume env.boundSet)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel env.volume_boundSet_pos.ne' env.volume_boundSet_ne_top, mul_one]

private lemma prob_leaf0_preimage_eq_integral_volume {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {rad : Ω → ℝ} {fX : ℝ → ℝ} {rMin rMax : ℝ}
    (hrlt : rMin < rMax) (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (fX r))
      env.measure)
    (hfX_int : Integrable fX) (hfX_nonneg : ∀ r, 0 ≤ fX r)
    (hfX_supp : ∀ r, r ∉ Set.Icc rMin rMax → fX r = 0)
    {S : Set (Closeds (EuclideanSpace ℝ (Fin 2)))} (hS : MeasurableSet S)
    {posSet : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hpos_eq : ∀ r p, translateCloseds p (closedBallClosed 0 r) ∈ S ↔ p ∈ posSet r)
    (hpos_sub : ∀ r ∈ Set.Icc rMin rMax, posSet r ⊆ env.boundSet)
    (hpos_bdd : ∀ r, Bornology.IsBounded (posSet r)) :
    (env.measure (env.leaf 0 ⁻¹' S)).toReal =
      (MeasureTheory.volume.real env.boundSet)⁻¹ *
        ∫ r in rMin..rMax, fX r * MeasureTheory.volume.real (posSet r) := by
  have := env.isProb
  let T : Set (EuclideanSpace ℝ (Fin 2) × Closeds (EuclideanSpace ℝ (Fin 2))) :=
    (fun q ↦ translateCloseds q.1 q.2) ⁻¹' S
  have hT : MeasurableSet T := hS.preimage measurable_translateCloseds
  let F : Closeds (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ := fun X ↦
    MeasureTheory.volume (env.boundSet ∩
      {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p X ∈ S})
  have hF_meas : Measurable F := by
    have hBS : MeasurableSet ((env.boundSet ×ˢ Set.univ) ∩ T) :=
      (env.measurable_boundSet.prod MeasurableSet.univ).inter hT
    simpa [F, T, Set.inter_def] using
      measurable_measure_prodMk_right (μ := MeasureTheory.volume) hBS
  have hm_shape : Measurable (env.shape 0) :=
    (isConnectedRandomClosedSet_iff.mp (env.shape_connected_closed 0)).1.2
  have hlin : env.measure (env.leaf 0 ⁻¹' S) * MeasureTheory.volume env.boundSet =
      ∫⁻ r, ENNReal.ofReal (fX r) * F (closedBallClosed 0 r) ∂MeasureTheory.volume := by
    rw [measure_leaf0_eq_lintegral_local env hS, lintegral_map hF_meas hm_shape]
    have hfun : (fun ω ↦ F (env.shape 0 ω)) = fun ω ↦ F (closedBallClosed 0 (rad ω)) := by
      ext ω; rw [hshape]
    have hmap := lintegral_map' (μ := env.measure) (f := F ∘ fun r ↦ closedBallClosed 0 r)
      (g := rad) (hF_meas.comp measurable_closedBallClosed).aemeasurable hrad.aemeasurable
    dsimp only [Function.comp_def] at hmap
    rw [hfun, ← hmap, hrad.map_eq]
    exact lintegral_withDensity_eq_lintegral_mul₀
      hfX_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (hF_meas.comp measurable_closedBallClosed).aemeasurable
  let g : ℝ → ℝ := fun r ↦ fX r * MeasureTheory.volume.real (posSet r)
  have hg_eq : ∀ r : ℝ,
      ENNReal.ofReal (fX r) * F (closedBallClosed 0 r) =
        ENNReal.ofReal ((Set.Icc rMin rMax).indicator g r) := by
    intro r
    by_cases hr : r ∈ Set.Icc rMin rMax
    · have hinter : env.boundSet ∩
          {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p (closedBallClosed 0 r) ∈ S} =
          posSet r := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hpos_eq r p]
        exact ⟨And.right, fun hp ↦ ⟨hpos_sub r hr hp, hp⟩⟩
      have hF_eq :
          F (closedBallClosed 0 r) = ENNReal.ofReal (MeasureTheory.volume.real (posSet r)) := by
        dsimp only [F]
        rw [hinter, measureReal_def, ENNReal.ofReal_toReal (hpos_bdd r).measure_lt_top.ne]
      rw [hF_eq, Set.indicator_of_mem hr, ← ENNReal.ofReal_mul (hfX_nonneg r)]
    · rw [hfX_supp r hr, Set.indicator_of_notMem hr, ENNReal.ofReal_zero, zero_mul]
  have hmeas_vol : Measurable (fun r : ℝ ↦ (F (closedBallClosed 0 r)).toReal) :=
    (hF_meas.comp measurable_closedBallClosed).ennreal_toReal
  have hg_int : Integrable ((Set.Icc rMin rMax).indicator g) := by
    have hagree : (Set.Icc rMin rMax).indicator g =
        fun r ↦ (Set.Icc rMin rMax).indicator (fun t ↦ (F (closedBallClosed 0 t)).toReal) r *
          fX r := by
      ext r
      by_cases hr : r ∈ Set.Icc rMin rMax
      · have hinter : env.boundSet ∩
            {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p (closedBallClosed 0 r) ∈ S} =
            posSet r := by
          ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hpos_eq r p]
          exact ⟨And.right, fun hp ↦ ⟨hpos_sub r hr hp, hp⟩⟩
        simp only [Set.indicator_of_mem hr, g, F, hinter, measureReal_def]; ring
      · simp [Set.indicator_of_notMem hr]
    rw [hagree]
    refine Integrable.bdd_mul (c := MeasureTheory.volume.real env.boundSet) hfX_int ?_ ?_
    · exact (hmeas_vol.indicator measurableSet_Icc).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun r ↦ ?_
      have hnn : 0 ≤ (Set.Icc rMin rMax).indicator (fun t ↦ (F (closedBallClosed 0 t)).toReal) r :=
        Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) r
      rw [Real.norm_of_nonneg hnn]
      by_cases hr : r ∈ Set.Icc rMin rMax
      · rw [Set.indicator_of_mem hr]
        exact ENNReal.toReal_mono env.volume_boundSet_ne_top
          (MeasureTheory.measure_mono Set.inter_subset_left)
      · rw [Set.indicator_of_notMem hr]
        exact MeasureTheory.measureReal_nonneg
  have hnn : ∀ᵐ r ∂MeasureTheory.volume, 0 ≤ (Set.Icc rMin rMax).indicator g r :=
    Filter.Eventually.of_forall fun r ↦ Set.indicator_nonneg (fun _ _ ↦
      mul_nonneg (hfX_nonneg _) MeasureTheory.measureReal_nonneg) r
  have hint_eq : env.measure (env.leaf 0 ⁻¹' S) * MeasureTheory.volume env.boundSet =
      ENNReal.ofReal (∫ r in rMin..rMax, g r) := by
    rw [hlin]
    simp_rw [hg_eq]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hnn,
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hrlt.le]
  have hreal := congrArg ENNReal.toReal hint_eq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal] at hreal
  · have hb_pos : 0 < MeasureTheory.volume.real env.boundSet :=
      ENNReal.toReal_pos env.volume_boundSet_pos.ne' env.volume_boundSet_ne_top
    simp_rw [← measureReal_def] at hreal
    rw [← measureReal_def, ← hreal, mul_comm ((MeasureTheory.volume.real env.boundSet)⁻¹),
      mul_assoc, mul_inv_cancel₀ hb_pos.ne', mul_one]
  · exact intervalIntegral.integral_nonneg hrlt.le fun r _ ↦
      mul_nonneg (hfX_nonneg r) MeasureTheory.measureReal_nonneg

/-- Eq. (13) (`prior.tex:432, 843-863`): for circular leaves of radius `rad`
with density `fX` supported on `[rMin, rMax]`, the inclusion probability `Q_{a, 0}(v)` equals
`|B|⁻¹ ∫_{rMin}^{rMax} fX(r) * |p_{r, v}| dr`. -/
theorem inclusionProb_eq_integral_volume_possiblePos {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {rad : Ω → ℝ} {fX : ℝ → ℝ} {rMin rMax : ℝ}
    (_hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (fX r))
      env.measure)
    (hfX_int : Integrable fX) (hfX_nonneg : ∀ r, 0 ≤ fX r)
    (hfX_supp : ∀ r, r ∉ Set.Icc rMin rMax → fX r = 0)
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (hva : v ⊆ a)
    (hsub : ∀ r ∈ Set.Icc rMin rMax, possiblePos a v r ⊆ env.boundSet) :
    inclusionProb env 0 a v =
      (MeasureTheory.volume.real env.boundSet)⁻¹ *
        ∫ r in rMin..rMax, fX r * MeasureTheory.volume.real (possiblePos a v r) := by
  have hpre : leafHitEq env.leaf 0 a v =
      env.leaf 0 ⁻¹' {C : Closeds (EuclideanSpace ℝ (Fin 2)) |
        (C : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _) = (v : Set _)} := by
    ext ω; simp [mem_leafHitEq_iff]
  rw [inclusionProb_def, hpre]
  exact prob_leaf0_preimage_eq_integral_volume env hrlt hshape hrad hfX_int hfX_nonneg
    hfX_supp (measurableSet_closeds_inter_eq a v)
    (fun r p ↦ leafHitEq_zero_eq_possiblePos hva) hsub (fun r ↦ isBounded_possiblePos hv r)

/-- Non-empty version of Eq. (13) (`prior.tex:432, 843-863`):
`P(L_{a, 0} ≠ ∅) = |B|⁻¹ ∫_{rMin}^{rMax} fX(r) * |\bar{p}_{r, ∅}| dr`. -/
theorem prob_leafHitNonempty_eq_integral_volume_nonEmptyPos {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {rad : Ω → ℝ} {fX : ℝ → ℝ} {rMin rMax : ℝ}
    (_hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (fX r))
      env.measure)
    (hfX_int : Integrable fX) (hfX_nonneg : ∀ r, 0 ≤ fX r)
    (hfX_supp : ∀ r, r ∉ Set.Icc rMin rMax → fX r = 0)
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ r ∈ Set.Icc rMin rMax, nonEmptyPos a r ⊆ env.boundSet) :
    (env.measure (leafHitNonempty env.leaf 0 a)).toReal =
      (MeasureTheory.volume.real env.boundSet)⁻¹ *
        ∫ r in rMin..rMax, fX r * MeasureTheory.volume.real (nonEmptyPos a r) := by
  have hpre : leafHitNonempty env.leaf 0 a =
      env.leaf 0 ⁻¹' {C : Closeds (EuclideanSpace ℝ (Fin 2)) |
        ((C : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _)).Nonempty} := by
    ext ω; simp [mem_leafHitNonempty_iff]
  rw [hpre]
  exact prob_leaf0_preimage_eq_integral_volume env hrlt hshape hrad hfX_int hfX_nonneg
    hfX_supp (measurableSet_closeds_inter_nonempty a)
    (fun r p ↦ leafHitNonempty_zero_eq_nonEmptyPos) hsub
    (fun r ↦ (isCompact_nonEmptyPos a r).isBounded)

end LeafProbabilityIntegral

/-! ### Circular arc integrand, `TauCeti.signedArea`, and 1D boundary-jump formula -/

section ArcIntegrandAndBoundaryJump

/-- Boundary area integrand `(1 / 2) * ⟨arcPoint x r t, c • unitDir t⟩ * r` (`prior.tex:824`,
884, 949). -/
noncomputable def arcAreaIntegrand (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪arcPoint x r t, c • EuclideanGeometry.unitDir t⟫_ℝ * r

lemma arcAreaIntegrand_def :
    arcAreaIntegrand = fun (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) ↦
      (1 / 2 : ℝ) * ⟪arcPoint x r t, c • EuclideanGeometry.unitDir t⟫_ℝ * r := by
  rfl

@[simp, grind =]
lemma arcAreaIntegrand_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    arcAreaIntegrand c x r t =
      (1 / 2 : ℝ) * ⟪arcPoint x r t, c • EuclideanGeometry.unitDir t⟫_ℝ * r := by
  rfl

/-- Agreement with `arcNormal v x t` when `c = outwardNormalSign v x`. -/
lemma arcAreaIntegrand_outwardNormalSign (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    arcAreaIntegrand (outwardNormalSign v x) x r t =
      (1 / 2 : ℝ) * ⟪arcPoint x r t, arcNormal v x t⟫_ℝ * r := by
  rw [arcAreaIntegrand_apply, arcNormal_def]

/-- Explicit trigonometric expansion of `arcAreaIntegrand`. -/
lemma arcAreaIntegrand_eq_trig (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    arcAreaIntegrand c x r t =
      (c / 2) * (r ^ 2 + r * (x 0 * Real.cos t + x 1 * Real.sin t)) := by
  rw [arcAreaIntegrand_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, arcPoint_def, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one]
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  linear_combination (c / 2) * r ^ 2 * htrig

/-- Mapping a circular arc via `EuclideanGeometry.planeToComplexL2` gives `circleMap`. -/
lemma planeToComplexL2_arcPoint (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    EuclideanGeometry.planeToComplexL2 (arcPoint x r t) =
      circleMap (EuclideanGeometry.planeToComplexL2 x) r t := by
  rw [arcPoint_def, map_add, map_smul, EuclideanGeometry.planeToComplexL2_unitDir]
  simp [circleMap, Complex.real_smul]

/-- `∫ t in a..b, arcAreaIntegrand c x r t` matches `c * TauCeti.signedArea` along the arc. -/
theorem integral_arcAreaIntegrand_eq_signedArea (c : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (r a b : ℝ) :
    ∫ t in a..b, arcAreaIntegrand c x r t =
      c * TauCeti.signedArea (EuclideanGeometry.planeToComplexL2 ∘ arcPoint x r) a b := by
  have hcomp : EuclideanGeometry.planeToComplexL2 ∘ arcPoint x r =
      circleMap (EuclideanGeometry.planeToComplexL2 x) r := by
    ext1 t; exact planeToComplexL2_arcPoint x r t
  rw [hcomp, TauCeti.signedArea_eq_of_ae_hasDerivAt
    (γ' := fun t ↦ circleMap 0 r t * Complex.I)
    (Filter.Eventually.of_forall fun t _ ↦ hasDerivAt_circleMap _ r t)]
  have hpt : ∀ t : ℝ,
      arcAreaIntegrand c x r t =
        c * (((circleMap (EuclideanGeometry.planeToComplexL2 x) r t).re *
            (circleMap 0 r t * Complex.I).im -
          (circleMap (EuclideanGeometry.planeToComplexL2 x) r t).im *
            (circleMap 0 r t * Complex.I).re) / 2) := fun t ↦ by
    rw [arcAreaIntegrand_eq_trig]
    simp only [circleMap, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      zero_add, EuclideanGeometry.planeToComplexL2_re,
      EuclideanGeometry.planeToComplexL2_im]
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    linear_combination -(c / 2) * r ^ 2 * htrig
  simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_div]

/-- Full-circle specialization via `TauCeti.signedArea_circleMap`. -/
theorem integral_arcAreaIntegrand_two_pi (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand c x r t = c * Real.pi * r ^ 2 := by
  have hcomp : EuclideanGeometry.planeToComplexL2 ∘ arcPoint x r =
      circleMap (EuclideanGeometry.planeToComplexL2 x) r := by
    ext1 t; exact planeToComplexL2_arcPoint x r t
  have harea := TauCeti.signedArea_circleMap (EuclideanGeometry.planeToComplexL2 x) r 0
  rw [zero_add] at harea
  rw [integral_arcAreaIntegrand_eq_signedArea, hcomp, harea, mul_assoc]

/-- Signed boundary jump of a 1D set `S ⊆ ℝ` at `e`: `1` for left-in/right-out, `-1` for
left-out/right-in, and `0` when both one-sided limits agree. -/
noncomputable def boundaryJump1D (S : Set ℝ) (e : ℝ) : ℝ := by
  classical
  exact (if ∃ δ > 0, Set.Ioo (e - δ) e ⊆ S then (1 : ℝ) else 0) -
    (if ∃ δ > 0, Set.Ioo e (e + δ) ⊆ S then (1 : ℝ) else 0)

lemma boundaryJump1D_def :
    boundaryJump1D = fun (S : Set ℝ) (e : ℝ) ↦ by
      classical
      exact (if ∃ δ > 0, Set.Ioo (e - δ) e ⊆ S then (1 : ℝ) else 0) -
        (if ∃ δ > 0, Set.Ioo e (e + δ) ⊆ S then (1 : ℝ) else 0) := by
  rfl

private lemma open_preconnected_dichotomy {S U : Set ℝ} {E : Finset ℝ}
    (hconst : ∀ u : ℝ, u ∉ (E : Set ℝ) →
      ∃ δ > 0, Set.Ioo (u - δ) (u + δ) ⊆ S ∨ Disjoint (Set.Ioo (u - δ) (u + δ)) S)
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_disj : Disjoint U (E : Set ℝ)) :
    U ⊆ S ∨ Disjoint U S := by
  let U₁ : Set ℝ := {u ∈ U | ∃ δ > 0, Set.Ioo (u - δ) (u + δ) ⊆ S}
  let U₀ : Set ℝ := {u ∈ U | ∃ δ > 0, Disjoint (Set.Ioo (u - δ) (u + δ)) S}
  have hU₁_open : IsOpen U₁ := Metric.isOpen_iff.mpr fun u ⟨huU, δ, hδ, hsub⟩ ↦ by
    rcases Metric.isOpen_iff.mp hU_open u huU with ⟨η, hη, hball⟩
    let ρ := min δ η / 2
    refine ⟨ρ, by positivity, fun v hv ↦ ⟨hball (Metric.ball_subset_ball
      (by dsimp [ρ]; linarith [min_le_right δ η]) hv), ρ, by positivity, fun t ht ↦ hsub ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
    exact ⟨by dsimp [ρ] at *; linarith [ht.1, min_le_left δ η, hv.1],
      by dsimp [ρ] at *; linarith [ht.2, min_le_left δ η, hv.2]⟩
  have hU₀_open : IsOpen U₀ := Metric.isOpen_iff.mpr fun u ⟨huU, δ, hδ, hdisj⟩ ↦ by
    rcases Metric.isOpen_iff.mp hU_open u huU with ⟨η, hη, hball⟩
    let ρ := min δ η / 2
    refine ⟨ρ, by positivity, fun v hv ↦ ⟨hball (Metric.ball_subset_ball
      (by dsimp [ρ]; linarith [min_le_right δ η]) hv), ρ, by positivity,
      hdisj.mono_left fun t ht ↦ ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
    exact ⟨by dsimp [ρ] at *; linarith [ht.1, min_le_left δ η, hv.1],
      by dsimp [ρ] at *; linarith [ht.2, min_le_left δ η, hv.2]⟩
  have hU_disj10 : Disjoint U₁ U₀ := Set.disjoint_left.mpr fun u ⟨_, δ₁, hδ₁, hsub⟩
      ⟨_, δ₀, hδ₀, hdisj⟩ ↦
    Set.disjoint_left.mp hdisj
      ⟨sub_lt_self u hδ₀, lt_add_of_pos_right u hδ₀⟩
      (hsub ⟨sub_lt_self u hδ₁, lt_add_of_pos_right u hδ₁⟩)
  have hU_cov : U ⊆ U₁ ∪ U₀ := fun u hu ↦ by
    rcases hconst u (Set.disjoint_left.mp hU_disj hu) with ⟨δ, hδ, h | h⟩
    · exact Or.inl ⟨hu, δ, hδ, h⟩
    · exact Or.inr ⟨hu, δ, hδ, h⟩
  by_cases h1 : (U ∩ U₁).Nonempty
  · exact Or.inl ((hU_conn.subset_left_of_subset_union hU₁_open hU₀_open hU_disj10 hU_cov h1).trans
      fun u ⟨_, δ, hδ, hsub⟩ ↦ hsub ⟨sub_lt_self u hδ, lt_add_of_pos_right u hδ⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    refine Or.inr (Set.disjoint_left.mpr fun u hu huS ↦ ?_)
    have hu0 : u ∈ U₀ := (hU_cov hu).resolve_left fun hu1 ↦
      Set.notMem_empty u (h1 ▸ ⟨hu, hu1⟩)
    rcases hu0 with ⟨_, δ, hδ, hdisj⟩
    exact Set.disjoint_left.mp hdisj ⟨sub_lt_self u hδ, lt_add_of_pos_right u hδ⟩ huS

private lemma disjoint_of_bdd_unbounded {S U : Set ℝ} (hS_bdd : Bornology.IsBounded S)
    (h_unbdd : ¬ Bornology.IsBounded U) (hdich : U ⊆ S ∨ Disjoint U S) : Disjoint U S :=
  hdich.resolve_left fun hsub ↦ h_unbdd (hS_bdd.subset hsub)

/-- 1D boundary-jump integration formula: if `S ⊆ ℝ` is bounded and locally constant off a finite
set `E`, then `volume.real S = ∑ e ∈ E, boundaryJump1D S e * e`. -/
theorem volume_real_eq_sum_boundaryJump1D {S : Set ℝ}
    (hS_bdd : Bornology.IsBounded S) (E : Finset ℝ)
    (hconst : ∀ u : ℝ, u ∉ (E : Set ℝ) →
      ∃ δ > 0, Set.Ioo (u - δ) (u + δ) ⊆ S ∨ Disjoint (Set.Ioo (u - δ) (u + δ)) S) :
    MeasureTheory.volume.real S = ∑ e ∈ E, boundaryJump1D S e * e := by
  classical
  let L : List ℝ := E.sort (· ≤ ·)
  have hsort : L.SortedLT := Finset.sortedLT_sort E
  have hmemL : ∀ e, e ∈ L ↔ e ∈ E := fun e ↦ Finset.mem_sort _
  cases hlen : L.length with
  | zero =>
    have hE : E = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
      have hm := (hmemL e).mpr he
      rw [List.eq_nil_of_length_eq_zero hlen] at hm
      exact List.not_mem_nil hm
    subst hE
    have hdisj : Disjoint (Set.univ : Set ℝ) S :=
      disjoint_of_bdd_unbounded hS_bdd (fun hb ↦ by
        rcases (Metric.isBounded_iff_subset_closedBall 0).mp hb with ⟨R, hR⟩
        have hmem := hR (Set.mem_univ (|R| + 1))
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
          (by positivity)] at hmem
        linarith [le_abs_self R])
        (open_preconnected_dichotomy hconst isOpen_univ isPreconnected_univ (by simp))
    have hS0 : S = ∅ := Set.eq_empty_of_subset_empty fun u hu ↦
      False.elim (Set.disjoint_left.mp hdisj (Set.mem_univ u) hu)
    simp [hS0]
  | succ m =>
    have hget : ∀ a b (ha : a < L.length) (hb : b < L.length), a = b →
        L[a]'ha = L[b]'hb := by
      rintro a b ha hb rfl; rfl
    have hLt : ∀ {i j : ℕ} (hi : i < m + 1) (hj : j < m + 1), i < j →
        L[i]'(hlen ▸ hi) < L[j]'(hlen ▸ hj) :=
      fun hi hj hij ↦ List.sortedLT_iff_getElem_lt_getElem_of_lt.mp hsort hij
    have hdisj_left : Disjoint (Set.Iio (L[0]'(by omega))) S :=
      disjoint_of_bdd_unbounded hS_bdd
        (fun hb ↦ by
          rcases (Metric.isBounded_iff_subset_closedBall 0).mp hb with ⟨R, hR⟩
          let u := min (L[0]'(by omega)) (-|R|) - 1
          have hu_mem : u ∈ Set.Iio (L[0]'(by omega)) := by
            rw [Set.mem_Iio]; dsimp [u]; linarith [min_le_left (L[0]'(by omega)) (-|R|)]
          have hu_ball := hR hu_mem
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu_ball
          have h1 : -u ≤ |u| := neg_le_abs u
          have h2 : u ≤ -|R| - 1 := by
            dsimp [u]; linarith [min_le_right (L[0]'(by omega)) (-|R|)]
          have h3 : R ≤ |R| := le_abs_self R
          linarith)
        (open_preconnected_dichotomy hconst isOpen_Iio isPreconnected_Iio
          (Set.disjoint_left.mpr fun u hu he ↦ by
            rcases List.mem_iff_getElem.mp ((hmemL u).mpr he) with ⟨k, hk, rfl⟩
            rw [hlen] at hk
            rcases Nat.eq_zero_or_pos k with rfl | hkp
            · exact hu.ne rfl
            · have := hLt (by omega) hk hkp; linarith [Set.mem_Iio.mp hu]))
    have hdisj_right : Disjoint (Set.Ioi (L[m]'(by omega))) S :=
      disjoint_of_bdd_unbounded hS_bdd
        (fun hb ↦ by
          rcases (Metric.isBounded_iff_subset_closedBall 0).mp hb with ⟨R, hR⟩
          let u := max (L[m]'(by omega)) (|R|) + 1
          have hu_mem : u ∈ Set.Ioi (L[m]'(by omega)) := by
            rw [Set.mem_Ioi]; dsimp [u]; linarith [le_max_left (L[m]'(by omega)) (|R|)]
          have hu_ball := hR hu_mem
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu_ball
          have h1 : u ≤ |u| := le_abs_self u
          have h2 : |R| + 1 ≤ u := by
            dsimp [u]; linarith [le_max_right (L[m]'(by omega)) (|R|)]
          have h3 : R ≤ |R| := le_abs_self R
          linarith)
        (open_preconnected_dichotomy hconst isOpen_Ioi isPreconnected_Ioi
          (Set.disjoint_left.mpr fun u hu he ↦ by
            rcases List.mem_iff_getElem.mp ((hmemL u).mpr he) with ⟨k, hk, rfl⟩
            rw [hlen] at hk
            have hkm : k ≤ m := Nat.lt_succ_iff.mp hk
            rcases eq_or_lt_of_le hkm with rfl | hlt
            · exact hu.ne' rfl
            · have := hLt hk (by omega) hlt; linarith [Set.mem_Ioi.mp hu]))
    have hdich_iv : ∀ i : Fin m,
        Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) ⊆ S ∨
          Disjoint (Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega))) S := fun i ↦
      open_preconnected_dichotomy hconst isOpen_Ioo isPreconnected_Ioo
        (Set.disjoint_left.mpr fun u hu he ↦ by
          rcases List.mem_iff_getElem.mp ((hmemL u).mpr he) with ⟨k, hk, rfl⟩
          rw [hlen] at hk
          rcases lt_trichotomy k i.1 with h1 | rfl | h2
          · have := hLt hk (by omega) h1; linarith [hu.1]
          · exact hu.1.ne rfl
          · have hk1 : i.1 + 1 ≤ k := Nat.succ_le_of_lt h2
            rcases eq_or_lt_of_le hk1 with rfl | h3
            · exact hu.2.ne rfl
            · have := hLt (by omega) hk h3; linarith [hu.2])
    let σ : Fin m → ℝ := fun i ↦
      if Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) ⊆ S then 1 else 0
    let active : Finset (Fin m) := Finset.univ.filter fun i ↦
      Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) ⊆ S
    let U : Set ℝ := ⋃ i ∈ active, Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega))
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion active fun _ _ ↦ measurableSet_Ioo
    have hSU_ae : S =ᵐ[MeasureTheory.volume] U := by
      have hdiff_sub : (S \ U) ∪ (U \ S) ⊆ (E : Set ℝ) := by
        intro u hu
        by_contra huE
        have hnot_eq : ∀ k : ℕ, (hk : k < m + 1) → u ≠ L[k]'(by omega) := fun k hk heq ↦
          huE ((hmemL u).mp (heq ▸ List.getElem_mem (by omega)))
        have hu_cov : u ∈ Set.Iio (L[0]'(by omega)) ∨ u ∈ Set.Ioi (L[m]'(by omega)) ∨
            ∃ i : Fin m, u ∈ Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) := by
          rcases lt_or_gt_of_ne (hnot_eq 0 (by omega)) with hlt0 | hgt0
          · exact Or.inl hlt0
          · rcases lt_or_gt_of_ne (hnot_eq m (by omega)) with hltm | hgtm
            · right; right
              let s := (Finset.range (m + 1)).filter fun k ↦ ∃ hk : k < m + 1, L[k]'(by omega) < u
              have hs0 : 0 ∈ s := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), by omega, hgt0⟩
              let k := s.max' ⟨0, hs0⟩
              have hk_mem := Finset.max'_mem s ⟨0, hs0⟩
              rcases Finset.mem_filter.mp hk_mem with ⟨hk_rng, hk_lt, hLk_u⟩
              have hk_m : k < m := by
                by_contra hk_ge
                have hkm : k = m := Nat.le_antisymm
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_rng)) (not_lt.mp hk_ge)
                have hEq : L[k]'(by omega) = L[m]'(by omega) := hget k m (by omega) (by omega) hkm
                rw [hEq] at hLk_u
                linarith
              have hk1_nmem : k + 1 ∉ s := fun hmem ↦
                Nat.not_succ_le_self k (Finset.le_max' s (k + 1) hmem)
              have hu_le : u ≤ L[k + 1]'(by omega) := by
                by_contra hgt1
                push Not at hgt1
                exact hk1_nmem (Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), by omega, hgt1⟩)
              exact ⟨⟨k, hk_m⟩, hLk_u, lt_of_le_of_ne hu_le (hnot_eq (k + 1) (by omega))⟩
            · exact Or.inr (Or.inl hgtm)
        rcases hu_cov with hL0 | hLm | ⟨i, hi⟩
        · rcases hu with ⟨huS, _⟩ | ⟨huU, _⟩
          · exact Set.disjoint_left.mp hdisj_left hL0 huS
          · rcases Set.mem_iUnion₂.mp huU with ⟨j, _, hj⟩
            have hle0 : L[0]'(by omega) ≤ L[j.1]'(by omega) := by
              rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
              · rw [hget 0 j.1 (by omega) (by omega) h0.symm]
              · exact (hLt (by omega) (by omega) hpos).le
            linarith [Set.mem_Iio.mp hL0, hj.1]
        · rcases hu with ⟨huS, _⟩ | ⟨huU, _⟩
          · exact Set.disjoint_left.mp hdisj_right hLm huS
          · rcases Set.mem_iUnion₂.mp huU with ⟨j, _, hj⟩
            have hlem : L[j.1 + 1]'(by omega) ≤ L[m]'(by omega) := by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt j.2) with hEq | hlt
              · rw [hget (j.1 + 1) m (by omega) (by omega) hEq]
              · exact (hLt (by omega) (by omega) hlt).le
            linarith [Set.mem_Ioi.mp hLm, hj.2]
        · rcases hdich_iv i with hsub | hdisj
          · rcases hu with ⟨_, huU⟩ | ⟨_, huS⟩
            · exact huU (Set.mem_iUnion₂.mpr
                ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, hi⟩)
            · exact huS (hsub hi)
          · rcases hu with ⟨huS, _⟩ | ⟨huU, _⟩
            · exact Set.disjoint_left.mp hdisj hi huS
            · rcases Set.mem_iUnion₂.mp huU with ⟨j, hj_act, hj⟩
              have hdisj_ij : ∀ p q : Fin m, p < q →
                  L[p.1 + 1]'(by omega) ≤ L[q.1]'(by omega) := fun p q hpq ↦ by
                rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpq) with hEq | hlt
                · rw [hget (p.1 + 1) q.1 (by omega) (by omega) hEq]
                · exact (hLt (by omega) (by omega) hlt).le
              rcases lt_trichotomy i j with hij | rfl | hji
              · have := hdisj_ij i j hij; linarith [hi.2, hj.1]
              · exact Set.disjoint_left.mp hdisj hi ((Finset.mem_filter.mp hj_act).2 hj)
              · have := hdisj_ij j i hji; linarith [hi.1, hj.2]
      have hAE : MeasureTheory.volume ((S \ U) ∪ (U \ S)) = 0 :=
        measure_mono_null hdiff_sub (E.finite_toSet.measure_zero MeasureTheory.volume)
      refine Filter.Eventually.mono
        (mem_ae_iff.mpr (by rw [compl_compl]; exact hAE)) fun u hu ↦ ?_
      by_cases huS : u ∈ S <;> by_cases huU : u ∈ U
      · exact ⟨fun _ ↦ huU, fun _ ↦ huS⟩
      · exfalso; exact hu (Or.inl ⟨huS, huU⟩)
      · exfalso; exact hu (Or.inr ⟨huU, huS⟩)
      · exact ⟨fun h ↦ False.elim (huS h), fun h ↦ False.elim (huU h)⟩
    have hvol_U : MeasureTheory.volume.real S =
        ∑ i : Fin m, σ i * (L[i.1 + 1]'(by omega) - L[i.1]'(by omega)) := by
      rw [MeasureTheory.measureReal_congr hSU_ae]
      have hpw : (active : Set (Fin m)).PairwiseDisjoint
          (fun i ↦ Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega))) := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro u hui huj
        rcases lt_or_gt_of_ne hij with h | h
        · have hle : L[i.1 + 1]'(by omega) ≤ L[j.1]'(by omega) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with heq | hlt
            · rw [hget (i.1 + 1) j.1 (by omega) (by omega) heq]
            · exact (hLt (by omega) (by omega) hlt).le
          linarith [hui.2, huj.1]
        · have hle : L[j.1 + 1]'(by omega) ≤ L[i.1]'(by omega) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with heq | hlt
            · rw [hget (j.1 + 1) i.1 (by omega) (by omega) heq]
            · exact (hLt (by omega) (by omega) hlt).le
          linarith [huj.2, hui.1]
      rw [measureReal_def, MeasureTheory.measure_biUnion_finset hpw fun _ _ ↦ measurableSet_Ioo,
        ENNReal.toReal_sum fun i _ ↦ Real.volume_Ioo.symm ▸ ENNReal.ofReal_ne_top]
      have hterm : ∀ i : Fin m,
          (MeasureTheory.volume (Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)))).toReal =
            L[i.1 + 1]'(by omega) - L[i.1]'(by omega) := fun i ↦ by
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal
          (sub_nonneg.mpr (hLt (by omega) (by omega) (Nat.lt_succ_self i.1)).le)]
      simp_rw [hterm]
      dsimp only [active]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) ⊆ S
      · simp [σ, hi]
      · simp [σ, hi]
    have hleft_jump : ∀ j : Fin (m + 1),
        (if ∃ δ > 0, Set.Ioo (L[j.1]'(by omega) - δ) (L[j.1]'(by omega)) ⊆ S then
          (1 : ℝ) else 0) =
          if h : 0 < j.1 then σ ⟨j.1 - 1, by omega⟩ else 0 := fun j ↦ by
      rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
      · rw [dite_eq_right (by omega), ite_eq_right]
        rintro ⟨δ, hδ, hsub⟩
        have hmem : L[j.1]'(by omega) - δ / 2 ∈
            Set.Ioo (L[j.1]'(by omega) - δ) (L[j.1]'(by omega)) :=
          ⟨by linarith, by linarith⟩
        have hio : L[j.1]'(by omega) - δ / 2 ∈ Set.Iio (L[0]'(by omega)) := by
          simp only [Set.mem_Iio, hget j.1 0 (by omega) (by omega) h0]; linarith
        exact Set.disjoint_left.mp hdisj_left hio (hsub hmem)
      · rw [dite_eq_left hpos]
        let i : Fin m := ⟨j.1 - 1, by omega⟩
        have hij : i.1 + 1 = j.1 := Nat.sub_add_cancel hpos
        have hlt_ij : L[i.1]'(by omega) < L[j.1]'(by omega) :=
          hLt (by omega) (by omega) (by omega)
        dsimp only [σ]
        by_cases hsub : Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) ⊆ S
        · rw [ite_eq_left hsub, ite_eq_left]
          refine ⟨L[j.1]'(by omega) - L[i.1]'(by omega), sub_pos.mpr hlt_ij, fun t ht ↦ hsub ?_⟩
          refine ⟨by linarith [ht.1], ?_⟩
          rw [hget (i.1 + 1) j.1 (by omega) (by omega) hij]; exact ht.2
        · rw [ite_eq_right hsub, ite_eq_right]
          have hdisj := (hdich_iv i).resolve_left hsub
          rintro ⟨δ, hδ, hsub_δ⟩
          let η := min δ (L[j.1]'(by omega) - L[i.1]'(by omega))
          have hη : 0 < η := lt_min hδ (sub_pos.mpr hlt_ij)
          let t := L[j.1]'(by omega) - η / 2
          have ht_δ : t ∈ Set.Ioo (L[j.1]'(by omega) - δ) (L[j.1]'(by omega)) :=
            ⟨by dsimp [t]; linarith [min_le_left δ (L[j.1]'(by omega) - L[i.1]'(by omega))],
              by dsimp [t]; linarith⟩
          have ht_i : t ∈ Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) := by
            have hle := min_le_right δ (L[j.1]'(by omega) - L[i.1]'(by omega))
            refine ⟨by dsimp [t]; linarith, ?_⟩
            dsimp [t]; rw [hget (i.1 + 1) j.1 (by omega) (by omega) hij]; linarith
          exact Set.disjoint_left.mp hdisj ht_i (hsub_δ ht_δ)
    have hright_jump : ∀ j : Fin (m + 1),
        (if ∃ δ > 0, Set.Ioo (L[j.1]'(by omega)) (L[j.1]'(by omega) + δ) ⊆ S then
          (1 : ℝ) else 0) =
          if h : j.1 < m then σ ⟨j.1, h⟩ else 0 := fun j ↦ by
      rcases lt_or_ge j.1 m with hlt | hge
      · rw [dite_eq_left hlt]
        let i : Fin m := ⟨j.1, hlt⟩
        have hlt_ij : L[j.1]'(by omega) < L[j.1 + 1]'(by omega) :=
          hLt (by omega) (by omega) (Nat.lt_succ_self j.1)
        dsimp only [σ]
        by_cases hsub : Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) ⊆ S
        · rw [ite_eq_left hsub, ite_eq_left]
          exact ⟨L[j.1 + 1]'(by omega) - L[j.1]'(by omega), sub_pos.mpr hlt_ij, fun t ht ↦
            hsub ⟨ht.1, by linarith [ht.2]⟩⟩
        · rw [ite_eq_right hsub, ite_eq_right]
          have hdisj := (hdich_iv i).resolve_left hsub
          rintro ⟨δ, hδ, hsub_δ⟩
          let η := min δ (L[j.1 + 1]'(by omega) - L[j.1]'(by omega))
          have hη : 0 < η := lt_min hδ (sub_pos.mpr hlt_ij)
          let t := L[j.1]'(by omega) + η / 2
          have ht_δ : t ∈ Set.Ioo (L[j.1]'(by omega)) (L[j.1]'(by omega) + δ) :=
            ⟨by dsimp [t]; linarith,
              by dsimp [t]; linarith [min_le_left δ (L[j.1 + 1]'(by omega) - L[j.1]'(by omega))]⟩
          have ht_i : t ∈ Set.Ioo (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) :=
            ⟨by dsimp [t]; linarith,
              by dsimp [t]; linarith [min_le_right δ (L[j.1 + 1]'(by omega) - L[j.1]'(by omega))]⟩
          exact Set.disjoint_left.mp hdisj ht_i (hsub_δ ht_δ)
      · rw [dite_eq_right (not_lt.mpr hge), ite_eq_right]
        have hjm : j.1 = m := Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) hge
        rintro ⟨δ, hδ, hsub⟩
        have hmem : L[j.1]'(by omega) + δ / 2 ∈
            Set.Ioo (L[j.1]'(by omega)) (L[j.1]'(by omega) + δ) :=
          ⟨by linarith, by linarith⟩
        have hio : L[j.1]'(by omega) + δ / 2 ∈ Set.Ioi (L[m]'(by omega)) := by
          simp only [Set.mem_Ioi, hget j.1 m (by omega) (by omega) hjm]; linarith
        exact Set.disjoint_left.mp hdisj_right hio (hsub hmem)
    have hsum_E : ∑ e ∈ E, boundaryJump1D S e * e =
        ∑ j : Fin (m + 1), boundaryJump1D S (L[j.1]'(by omega)) * (L[j.1]'(by omega)) := by
      have hmap : ∑ e ∈ E, boundaryJump1D S e * e =
          (L.map (fun e ↦ boundaryJump1D S e * e)).sum := by
        have htoF : L.toFinset = E := by ext e; simp [hmemL]
        rw [← htoF, List.sum_toFinset _ hsort.nodup]
      rw [hmap]
      conv_lhs => rw [← List.ofFn_getElem (xs := L)]
      simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      exact Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ (fun _ ↦ rfl)
    rw [hvol_U, hsum_E]
    have hj_eq : ∀ j : Fin (m + 1),
        boundaryJump1D S (L[j.1]'(by omega)) * (L[j.1]'(by omega)) =
          (if h : 0 < j.1 then σ ⟨j.1 - 1, by omega⟩ * (L[j.1]'(by omega)) else 0) -
          (if h : j.1 < m then σ ⟨j.1, h⟩ * (L[j.1]'(by omega)) else 0) := fun j ↦ by
      rw [boundaryJump1D, hleft_jump j, hright_jump j]
      split_ifs <;> ring
    simp_rw [hj_eq, Finset.sum_sub_distrib]
    have hs1 : ∑ j : Fin (m + 1),
        (if h : 0 < j.1 then σ ⟨j.1 - 1, by omega⟩ * (L[j.1]'(by omega)) else 0) =
        ∑ i : Fin m, σ i * (L[i.1 + 1]'(by omega)) := by
      rw [Fin.sum_univ_succ]
      simp [Fin.val_succ]
    have hs2 : ∑ j : Fin (m + 1),
        (if h : j.1 < m then σ ⟨j.1, h⟩ * (L[j.1]'(by omega)) else 0) =
        ∑ i : Fin m, σ i * (L[i.1]'(by omega)) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc]
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

end ArcIntegrandAndBoundaryJump

/-! ### 2D Fubini slice reduction to circular arc integrals -/

section FubiniSliceReduction

/-- 2D Fubini horizontal-slice reduction: expresses `volume.real P` for a bounded measurable set
whose frontier consists locally of sphere arcs around centers `x ∈ a` as the sum of boundary
angular integrals around each `x ∈ a`. -/
theorem horiz_slice_integral_of_sphereBoundary
    (a : Finset (EuclideanSpace ℝ (Fin 2))) {r : ℝ} (hr : 0 < r)
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP_bdd : Bornology.IsBounded P) (hP_meas : MeasurableSet P)
    {BdryRel : EuclideanSpace ℝ (Fin 2) → Prop} [DecidablePred BdryRel]
    (hBdry_meas : MeasurableSet {p | BdryRel p})
    {sign : EuclideanSpace ℝ (Fin 2) → ℝ} (hsign : ∀ x ∈ a, sign x = 1 ∨ sign x = -1)
    (hlocal_off : ∀ p, p ∉ (⋃ x ∈ a, Metric.sphere x r) →
      ∃ δ > 0, Metric.ball p δ ⊆ P ∨ Disjoint (Metric.ball p δ) P)
    (hlocal_sphere : ∀ x ∈ a, ∀ p, dist p x = r → (∀ z ∈ a, z ≠ x → dist p z ≠ r) →
      (¬ BdryRel p → ∃ δ > 0, Metric.ball p δ ⊆ P ∨ Disjoint (Metric.ball p δ) P) ∧
      (BdryRel p → ∃ δ > 0, ∀ q ∈ Metric.ball p δ,
        q ∈ P ↔ (if sign x = 1 then dist q x ≤ r else r < dist q x))) :
    MeasureTheory.volume.real P =
      ∑ x ∈ a, ∫ t in (0 : ℝ)..(2 * Real.pi),
        if BdryRel (arcPoint x r t) then sign x * (arcPoint x r t) 0 * (r * Real.cos t) else 0 := by
  classical
  have hmp : MeasurePreserving EuclideanGeometry.planarMeasurableEquiv.symm
      (MeasureTheory.volume.prod MeasureTheory.volume) MeasureTheory.volume :=
    EuclideanGeometry.volume_preserving_planarMeasurableEquiv.symm
  have hIntP : Integrable (P.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    (integrableOn_const (hs := hP_bdd.measure_lt_top.ne)).integrable_indicator hP_meas
  have hIntProd : Integrable (fun q : ℝ × ℝ ↦
      P.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (EuclideanGeometry.planarPoint q.1 q.2))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hcomp := (hmp.integrable_comp_emb
      EuclideanGeometry.planarMeasurableEquiv.symm.measurableEmbedding).mpr hIntP
    simpa only [Function.comp_def, EuclideanGeometry.planarMeasurableEquiv_symm_apply] using hcomp
  have h_fubini : MeasureTheory.volume.real P =
      ∫ y : ℝ, MeasureTheory.volume.real {u : ℝ | EuclideanGeometry.planarPoint u y ∈ P} := by
    rw [← MeasureTheory.integral_indicator_one hP_meas, ← hmp.integral_comp']
    simp_rw [EuclideanGeometry.planarMeasurableEquiv_symm_apply]
    rw [MeasureTheory.integral_prod_symm _ hIntProd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hSy_meas : MeasurableSet {u : ℝ | EuclideanGeometry.planarPoint u y ∈ P} :=
      hP_meas.preimage (EuclideanGeometry.continuous_planarPoint.comp
        (continuous_id.prodMk continuous_const)).measurable
    have hind : (fun u : ℝ ↦
          P.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (EuclideanGeometry.planarPoint u y)) =
        {u : ℝ | EuclideanGeometry.planarPoint u y ∈ P}.indicator 1 := by
      ext u; by_cases hu : EuclideanGeometry.planarPoint u y ∈ P <;> simp [hu]
    dsimp only
    rw [hind, MeasureTheory.integral_indicator_one hSy_meas]
  let critY : Finset ℝ :=
    a.image (fun x ↦ x 1 + r) ∪ a.image (fun x ↦ x 1 - r) ∪
      (a ×ˢ a).image (fun q ↦ (circleInterPointPos q.1 q.2 r) 1) ∪
      (a ×ˢ a).image (fun q ↦ (circleInterPointNeg q.1 q.2 r) 1)
  let dx : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun x y ↦ Real.sqrt (r ^ 2 - (y - x 1) ^ 2)
  let fPlus : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x y ↦
    if BdryRel (EuclideanGeometry.planarPoint (x 0 + dx x y) y) then
      sign x * (x 0 + dx x y) else 0
  let fMinus : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x y ↦
    if BdryRel (EuclideanGeometry.planarPoint (x 0 - dx x y) y) then
      -sign x * (x 0 - dx x y) else 0
  have hslice : ∀ y : ℝ, y ∉ (critY : Set ℝ) →
      MeasureTheory.volume.real {u : ℝ | EuclideanGeometry.planarPoint u y ∈ P} =
        ∑ x ∈ a, if |y - x 1| < r then fPlus x y + fMinus x y else 0 := by
    intro y hy_crit
    let S_y : Set ℝ := {u : ℝ | EuclideanGeometry.planarPoint u y ∈ P}
    have hSy_bdd : Bornology.IsBounded S_y := by
      rcases (Metric.isBounded_iff_subset_closedBall 0).mp hP_bdd with ⟨R, hR⟩
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun u hu ↦ ?_⟩
      have hp := hR hu
      rw [Metric.mem_closedBall, dist_zero_right] at hp ⊢
      have h0 : |u| = |(EuclideanGeometry.planarPoint u y) 0| := by simp
      rw [Real.norm_eq_abs, h0]
      exact (PiLp.norm_apply_le (EuclideanGeometry.planarPoint u y) 0).trans hp
    have hno_two : ∀ x ∈ a, ∀ z ∈ a, x ≠ z → ∀ u : ℝ,
        ¬ (dist (EuclideanGeometry.planarPoint u y) x = r ∧
          dist (EuclideanGeometry.planarPoint u y) z = r) := by
      rintro x hx z hz hxz u ⟨hux, huz⟩
      have hle : dist x z ≤ 2 * r := by
        have htri := dist_triangle x (EuclideanGeometry.planarPoint u y) z
        rw [dist_comm x (EuclideanGeometry.planarPoint u y), hux, huz] at htri; linarith
      rcases (mem_sphere_inter_sphere_iff hxz hr hle).mp
          ⟨Metric.mem_sphere.mpr hux, Metric.mem_sphere.mpr huz⟩ with heq | heq
      · apply hy_crit
        have h1 : (EuclideanGeometry.planarPoint u y) 1 = (circleInterPointPos x z r) 1 :=
          congrArg (fun q ↦ q 1) heq
        rw [EuclideanGeometry.planarPoint_apply_one] at h1
        refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_image.mpr ⟨(x, z), Finset.mem_product.mpr ⟨hx, hz⟩, h1.symm⟩
      · apply hy_crit
        have h1 : (EuclideanGeometry.planarPoint u y) 1 = (circleInterPointNeg x z r) 1 :=
          congrArg (fun q ↦ q 1) heq
        rw [EuclideanGeometry.planarPoint_apply_one] at h1
        refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr ⟨(x, z), Finset.mem_product.mpr ⟨hx, hz⟩, h1.symm⟩
    have hy_ne_pm : ∀ x ∈ a, |y - x 1| ≠ r := by
      intro x hx heq
      apply hy_crit
      rcases eq_or_eq_neg_of_abs_eq heq with h | h
      · have hy' : x 1 + r = y := by linarith
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, hy'⟩))))
      · have hy' : x 1 - r = y := by linarith
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, hy'⟩))))
    let a_y := a.filter (fun x ↦ |y - x 1| < r)
    have hdx_pos : ∀ x ∈ a_y, 0 < dx x y := fun x hx ↦ by
      have hlt := (Finset.mem_filter.mp hx).2
      rw [abs_lt] at hlt
      exact Real.sqrt_pos.mpr (by nlinarith)
    have hdist_iff : ∀ x ∈ a_y, ∀ u : ℝ,
        dist (EuclideanGeometry.planarPoint u y) x = r ↔
          u = x 0 + dx x y ∨ u = x 0 - dx x y := fun x hx u ↦ by
      have hsq : (dx x y) ^ 2 = r ^ 2 - (y - x 1) ^ 2 := by
        have hlt := (Finset.mem_filter.mp hx).2
        rw [abs_lt] at hlt
        exact Real.sq_sqrt (by nlinarith)
      constructor
      · intro hd
        have h2 := EuclideanGeometry.dist_sq_eq (EuclideanGeometry.planarPoint u y) x
        rw [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
          hd] at h2
        have h3 : (u - x 0) ^ 2 = (dx x y) ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h | h
        · left; linarith
        · right; linarith
      · rintro (rfl | rfl)
        · rw [← sq_eq_sq₀ dist_nonneg hr.le, EuclideanGeometry.dist_sq_eq,
            EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
          linarith [hsq]
        · rw [← sq_eq_sq₀ dist_nonneg hr.le, EuclideanGeometry.dist_sq_eq,
            EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
          linarith [hsq]
    let ptMap : EuclideanSpace ℝ (Fin 2) × Bool → ℝ :=
      fun q ↦ q.1 0 + if q.2 then dx q.1 y else -dx q.1 y
    let E_y : Finset ℝ := (a_y ×ˢ ({true, false} : Finset Bool)).image ptMap
    have hconst : ∀ u : ℝ, u ∉ (E_y : Set ℝ) →
        ∃ δ > 0, Set.Ioo (u - δ) (u + δ) ⊆ S_y ∨ Disjoint (Set.Ioo (u - δ) (u + δ)) S_y := by
      intro u hu_not
      have hnot_sph : EuclideanGeometry.planarPoint u y ∉ ⋃ x ∈ a, Metric.sphere x r := by
        simp only [Set.mem_iUnion, Metric.mem_sphere, not_exists]
        intro x hxa hdist
        have hle : |y - x 1| ≤ r := by
          have h2 := EuclideanGeometry.dist_sq_eq (EuclideanGeometry.planarPoint u y) x
          rw [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
            hdist] at h2
          have hsq : (y - x 1) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (u - x 0)]
          nlinarith [sq_abs (y - x 1), abs_nonneg (y - x 1)]
        have hlt : |y - x 1| < r := lt_of_le_of_ne hle (hy_ne_pm x hxa)
        have hxa_y : x ∈ a_y := Finset.mem_filter.mpr ⟨hxa, hlt⟩
        apply hu_not
        rcases (hdist_iff x hxa_y u).mp hdist with rfl | rfl
        · refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, true),
            Finset.mem_product.mpr ⟨hxa_y, by simp⟩, by simp [ptMap]⟩)
        · refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, false),
            Finset.mem_product.mpr ⟨hxa_y, by simp⟩, by simp [ptMap, sub_eq_add_neg]⟩)
      rcases hlocal_off (EuclideanGeometry.planarPoint u y) hnot_sph with ⟨δ, hδ, hsub | hdisj⟩
      · refine ⟨δ, hδ, Or.inl fun t ht ↦ hsub ?_⟩
        rw [Metric.mem_ball, EuclideanGeometry.dist_planarPoint, sub_self, zero_pow two_ne_zero,
          add_zero, Real.sqrt_sq_eq_abs]
        exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · refine ⟨δ, hδ, Or.inr (Set.disjoint_left.mpr fun t ht htS ↦ ?_)⟩
        have hball : EuclideanGeometry.planarPoint t y ∈
            Metric.ball (EuclideanGeometry.planarPoint u y) δ := by
          rw [Metric.mem_ball, EuclideanGeometry.dist_planarPoint, sub_self, zero_pow two_ne_zero,
            add_zero, Real.sqrt_sq_eq_abs]
          exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact Set.disjoint_left.mp hdisj hball htS
    rw [volume_real_eq_sum_boundaryJump1D hSy_bdd E_y hconst]
    have hinj : Set.InjOn ptMap ((a_y ×ˢ ({true, false} : Finset Bool) : Finset _) : Set _) := by
      rintro ⟨x₁, b₁⟩ h₁ ⟨x₂, b₂⟩ h₂ heq
      have hx₁ : x₁ ∈ a_y := (Finset.mem_product.mp h₁).1
      have hx₂ : x₂ ∈ a_y := (Finset.mem_product.mp h₂).1
      have hd₁ : dist (EuclideanGeometry.planarPoint (ptMap (x₁, b₁)) y) x₁ = r := by
        refine (hdist_iff x₁ hx₁ _).mpr ?_
        cases b₁ <;> [right; left] <;> simp [ptMap, sub_eq_add_neg]
      have hd₂ : dist (EuclideanGeometry.planarPoint (ptMap (x₁, b₁)) y) x₂ = r := by
        rw [heq]; refine (hdist_iff x₂ hx₂ _).mpr ?_
        cases b₂ <;> [right; left] <;> simp [ptMap, sub_eq_add_neg]
      have hx_eq : x₁ = x₂ := by_contra fun hne ↦
        hno_two x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1 hne _ ⟨hd₁, hd₂⟩
      subst hx_eq
      have hp1 : 0 < dx x₁ y := hdx_pos x₁ hx₁
      cases b₁ <;> cases b₂ <;> first | rfl | (simp [ptMap] at heq; linarith)
    rw [Finset.sum_image (fun q₁ h₁ q₂ h₂ heq ↦ hinj h₁ h₂ heq), Finset.sum_product]
    have hbool : ∀ x ∈ a_y,
        (∑ b ∈ ({true, false} : Finset Bool), boundaryJump1D S_y (ptMap (x, b)) * ptMap (x, b)) =
          fPlus x y + fMinus x y := by
      intro x hx
      have hxa : x ∈ a := (Finset.mem_filter.mp hx).1
      have hdx : 0 < dx x y := hdx_pos x hx
      have hdx_sq : (dx x y) ^ 2 = r ^ 2 - (y - x 1) ^ 2 := by
        have hlt := (Finset.mem_filter.mp hx).2; rw [abs_lt] at hlt
        exact Real.sq_sqrt (by nlinarith)
      have hsum2 : (∑ b ∈ ({true, false} : Finset Bool),
          boundaryJump1D S_y (ptMap (x, b)) * ptMap (x, b)) =
          boundaryJump1D S_y (x 0 + dx x y) * (x 0 + dx x y) +
            boundaryJump1D S_y (x 0 - dx x y) * (x 0 - dx x y) := by
        rw [Finset.sum_pair (by decide)]; simp [ptMap, sub_eq_add_neg]
      rw [hsum2]
      have hjump_pm : ∀ (isPlus : Bool),
          boundaryJump1D S_y (if isPlus then x 0 + dx x y else x 0 - dx x y) =
            if BdryRel (EuclideanGeometry.planarPoint
                (if isPlus then x 0 + dx x y else x 0 - dx x y) y) then
              (if isPlus then sign x else -sign x) else 0 := by
        intro isPlus
        let u := if isPlus then x 0 + dx x y else x 0 - dx x y
        let p := EuclideanGeometry.planarPoint u y
        have hpx : dist p x = r := (hdist_iff x hx u).mpr (by cases isPlus <;> simp [u])
        have hother : ∀ z ∈ a, z ≠ x → dist p z ≠ r := fun z hza hzx hpz ↦
          hno_two x hxa z hza hzx.symm u ⟨hpx, hpz⟩
        rcases hlocal_sphere x hxa p hpx hother with ⟨hnot, hyes⟩
        by_cases hrel : BdryRel p
        · rw [ite_eq_left hrel]
          rcases hyes hrel with ⟨δ, hδ, hball⟩
          let η := min δ (dx x y)
          have hη : 0 < η := lt_min hδ hdx
          have hball_t : ∀ t ∈ Set.Ioo (u - η) (u + η),
              EuclideanGeometry.planarPoint t y ∈ Metric.ball p δ := fun t ht ↦ by
            rw [Metric.mem_ball, EuclideanGeometry.dist_planarPoint,
              sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_lt]
            have hle := min_le_left δ (dx x y)
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hside_lt : ∀ t ∈ Set.Ioo (u - η) u,
              if isPlus then dist (EuclideanGeometry.planarPoint t y) x < r
              else r < dist (EuclideanGeometry.planarPoint t y) x := fun t ht ↦ by
            have hle : η ≤ dx x y := min_le_right δ (dx x y)
            cases isPlus <;> dsimp only [u] at ht ⊢
            · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
              rw [← sq_lt_sq₀ hr.le dist_nonneg, EuclideanGeometry.dist_sq_eq,
                EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
              nlinarith [ht.2, hdx, hdx_sq]
            · simp only [↓reduceIte] at ht ⊢
              rw [← sq_lt_sq₀ dist_nonneg hr.le, EuclideanGeometry.dist_sq_eq,
                EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
              nlinarith [ht.1, ht.2, hle, hdx_sq]
          have hside_gt : ∀ t ∈ Set.Ioo u (u + η),
              if isPlus then r < dist (EuclideanGeometry.planarPoint t y) x
              else dist (EuclideanGeometry.planarPoint t y) x < r := fun t ht ↦ by
            have hle : η ≤ dx x y := min_le_right δ (dx x y)
            cases isPlus <;> dsimp only [u] at ht ⊢
            · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
              rw [← sq_lt_sq₀ dist_nonneg hr.le, EuclideanGeometry.dist_sq_eq,
                EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
              nlinarith [ht.1, ht.2, hle, hdx_sq]
            · simp only [↓reduceIte] at ht ⊢
              rw [← sq_lt_sq₀ hr.le dist_nonneg, EuclideanGeometry.dist_sq_eq,
                EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
              nlinarith [ht.1, hdx, hdx_sq]
          rcases hsign x hxa with hs | hs <;> cases isPlus
          · have hL : ¬ ∃ δ' > 0, Set.Ioo (u - δ') u ⊆ S_y := by
              rintro ⟨δ', hδ', hsub⟩
              let t := u - min δ' η / 2
              have ht1 : t ∈ Set.Ioo (u - δ') u :=
                ⟨by dsimp [t]; linarith [min_le_left δ' η, lt_min hδ' hη],
                  by dsimp [t]; linarith [lt_min hδ' hη]⟩
              have ht2 : t ∈ Set.Ioo (u - η) u :=
                ⟨by dsimp [t]; linarith [min_le_right δ' η, lt_min hδ' hη],
                  by dsimp [t]; linarith [lt_min hδ' hη]⟩
              have hp_in := (hball _ (hball_t t ⟨ht2.1, ht2.2.trans (by linarith)⟩)).mp (hsub ht1)
              simp only [hs, ↓reduceIte] at hp_in
              have hgt := hside_lt t ht2; simp only [Bool.false_eq_true, ↓reduceIte] at hgt
              linarith
            have hR : ∃ δ' > 0, Set.Ioo u (u + δ') ⊆ S_y := by
              refine ⟨η, hη, fun t ht ↦ (hball _ (hball_t t ⟨by linarith [ht.1], ht.2⟩)).mpr ?_⟩
              simp only [hs, ↓reduceIte]
              have hlt := hside_gt t ht; simp only [Bool.false_eq_true, ↓reduceIte] at hlt
              exact hlt.le
            dsimp only [u] at hL hR
            simp only [gt_iff_lt, Bool.false_eq_true, ↓reduceIte] at hL hR
            simp [boundaryJump1D, hL, hR, hs]
          · have hL : ∃ δ' > 0, Set.Ioo (u - δ') u ⊆ S_y := by
              refine ⟨η, hη, fun t ht ↦ (hball _ (hball_t t ⟨ht.1, by linarith [ht.2]⟩)).mpr ?_⟩
              simp only [hs, ↓reduceIte]
              have hlt := hside_lt t ht; simp only [↓reduceIte] at hlt
              exact hlt.le
            have hR : ¬ ∃ δ' > 0, Set.Ioo u (u + δ') ⊆ S_y := by
              rintro ⟨δ', hδ', hsub⟩
              let t := u + min δ' η / 2
              have ht1 : t ∈ Set.Ioo u (u + δ') :=
                ⟨by dsimp [t]; linarith [lt_min hδ' hη],
                  by dsimp [t]; linarith [min_le_left δ' η, lt_min hδ' hη]⟩
              have ht2 : t ∈ Set.Ioo u (u + η) :=
                ⟨by dsimp [t]; linarith [lt_min hδ' hη],
                  by dsimp [t]; linarith [min_le_right δ' η, lt_min hδ' hη]⟩
              have hp_in := (hball _ (hball_t t ⟨ht2.1.trans' (by linarith), ht2.2⟩)).mp (hsub ht1)
              simp only [hs, ↓reduceIte] at hp_in
              have hgt := hside_gt t ht2; simp only [↓reduceIte] at hgt
              linarith
            dsimp only [u] at hL hR
            simp only [gt_iff_lt, ↓reduceIte] at hL hR
            simp [boundaryJump1D, hL, hR, hs]
          · have hL : ∃ δ' > 0, Set.Ioo (u - δ') u ⊆ S_y := by
              refine ⟨η, hη, fun t ht ↦ (hball _ (hball_t t ⟨ht.1, by linarith [ht.2]⟩)).mpr ?_⟩
              have hne1 : sign x ≠ 1 := by linarith
              simp only [hne1, ↓reduceIte]
              have hgt := hside_lt t ht; simp only [Bool.false_eq_true, ↓reduceIte] at hgt
              exact hgt
            have hR : ¬ ∃ δ' > 0, Set.Ioo u (u + δ') ⊆ S_y := by
              rintro ⟨δ', hδ', hsub⟩
              let t := u + min δ' η / 2
              have ht1 : t ∈ Set.Ioo u (u + δ') :=
                ⟨by dsimp [t]; linarith [lt_min hδ' hη],
                  by dsimp [t]; linarith [min_le_left δ' η, lt_min hδ' hη]⟩
              have ht2 : t ∈ Set.Ioo u (u + η) :=
                ⟨by dsimp [t]; linarith [lt_min hδ' hη],
                  by dsimp [t]; linarith [min_le_right δ' η, lt_min hδ' hη]⟩
              have hp_in := (hball _ (hball_t t ⟨ht2.1.trans' (by linarith), ht2.2⟩)).mp (hsub ht1)
              have hne1 : sign x ≠ 1 := by linarith
              simp only [hne1, ↓reduceIte] at hp_in
              have hlt := hside_gt t ht2; simp only [Bool.false_eq_true, ↓reduceIte] at hlt
              linarith
            dsimp only [u] at hL hR
            simp only [gt_iff_lt, Bool.false_eq_true, ↓reduceIte] at hL hR
            simp [boundaryJump1D, hL, hR, hs]
          · have hL : ¬ ∃ δ' > 0, Set.Ioo (u - δ') u ⊆ S_y := by
              rintro ⟨δ', hδ', hsub⟩
              let t := u - min δ' η / 2
              have ht1 : t ∈ Set.Ioo (u - δ') u :=
                ⟨by dsimp [t]; linarith [min_le_left δ' η, lt_min hδ' hη],
                  by dsimp [t]; linarith [lt_min hδ' hη]⟩
              have ht2 : t ∈ Set.Ioo (u - η) u :=
                ⟨by dsimp [t]; linarith [min_le_right δ' η, lt_min hδ' hη],
                  by dsimp [t]; linarith [lt_min hδ' hη]⟩
              have hp_in := (hball _ (hball_t t ⟨ht2.1, ht2.2.trans (by linarith)⟩)).mp (hsub ht1)
              have hne1 : sign x ≠ 1 := by linarith
              simp only [hne1, ↓reduceIte] at hp_in
              have hlt := hside_lt t ht2; simp only [↓reduceIte] at hlt
              linarith
            have hR : ∃ δ' > 0, Set.Ioo u (u + δ') ⊆ S_y := by
              refine ⟨η, hη, fun t ht ↦ (hball _ (hball_t t ⟨by linarith [ht.1], ht.2⟩)).mpr ?_⟩
              have hne1 : sign x ≠ 1 := by linarith
              simp only [hne1, ↓reduceIte]
              have hgt := hside_gt t ht; simp only [↓reduceIte] at hgt
              exact hgt
            dsimp only [u] at hL hR
            simp only [gt_iff_lt, ↓reduceIte] at hL hR
            simp [boundaryJump1D, hL, hR, hs]
        · rw [ite_eq_right hrel]
          rcases hnot hrel with ⟨δ, hδ, hsub | hdisj⟩
          · have hL : ∃ δ' > 0, Set.Ioo (u - δ') u ⊆ S_y := ⟨δ, hδ, fun t ht ↦ hsub (by
              rw [Metric.mem_ball, EuclideanGeometry.dist_planarPoint, sub_self,
                zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_lt]
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩
            have hR : ∃ δ' > 0, Set.Ioo u (u + δ') ⊆ S_y := ⟨δ, hδ, fun t ht ↦ hsub (by
              rw [Metric.mem_ball, EuclideanGeometry.dist_planarPoint, sub_self,
                zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_lt]
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩
            dsimp only [u] at hL hR
            simp [boundaryJump1D, hL, hR]
          · have hL : ¬ ∃ δ' > 0, Set.Ioo (u - δ') u ⊆ S_y := by
              rintro ⟨δ', hδ', hsub'⟩
              let t := u - min δ' δ / 2
              have ht1 : t ∈ Set.Ioo (u - δ') u :=
                ⟨by dsimp [t]; linarith [min_le_left δ' δ, lt_min hδ' hδ],
                  by dsimp [t]; linarith [lt_min hδ' hδ]⟩
              have ht2 : EuclideanGeometry.planarPoint t y ∈ Metric.ball p δ := by
                rw [Metric.mem_ball, EuclideanGeometry.dist_planarPoint,
                  sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_lt]
                exact ⟨by dsimp [t]; linarith [min_le_right δ' δ, lt_min hδ' hδ],
                  by dsimp [t]; linarith [lt_min hδ' hδ]⟩
              exact Set.disjoint_left.mp hdisj ht2 (hsub' ht1)
            have hR : ¬ ∃ δ' > 0, Set.Ioo u (u + δ') ⊆ S_y := by
              rintro ⟨δ', hδ', hsub'⟩
              let t := u + min δ' δ / 2
              have ht1 : t ∈ Set.Ioo u (u + δ') :=
                ⟨by dsimp [t]; linarith [lt_min hδ' hδ],
                  by dsimp [t]; linarith [min_le_left δ' δ, lt_min hδ' hδ]⟩
              have ht2 : EuclideanGeometry.planarPoint t y ∈ Metric.ball p δ := by
                rw [Metric.mem_ball, EuclideanGeometry.dist_planarPoint,
                  sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_lt]
                exact ⟨by dsimp [t]; linarith [lt_min hδ' hδ],
                  by dsimp [t]; linarith [min_le_right δ' δ, lt_min hδ' hδ]⟩
              exact Set.disjoint_left.mp hdisj ht2 (hsub' ht1)
            dsimp only [u] at hL hR
            simp [boundaryJump1D, hL, hR]
      have hp := hjump_pm true
      have hm := hjump_pm false
      simp only [↓reduceIte, Bool.false_eq_true] at hp hm
      rw [hp, hm]
      simp only [fPlus, fMinus]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hbool, ← Finset.sum_filter]
  rw [h_fubini]
  have hae : (fun y : ℝ ↦ MeasureTheory.volume.real {u : ℝ | EuclideanGeometry.planarPoint u y ∈ P})
      =ᵐ[MeasureTheory.volume]
      fun y : ℝ ↦ ∑ x ∈ a, if |y - x 1| < r then fPlus x y + fMinus x y else 0 := by
    have hcompl : {y : ℝ | y ∉ (critY : Set ℝ)}ᶜ = (critY : Set ℝ) := by
      ext y; simp
    refine Filter.Eventually.mono (mem_ae_iff.mpr (by
      rw [hcompl]; exact critY.finite_toSet.measure_zero MeasureTheory.volume))
      fun y hy ↦ hslice y hy
  rw [integral_congr_ae hae]
  have hint_x : ∀ x ∈ a,
      Integrable (fun y : ℝ ↦ if |y - x 1| < r then fPlus x y + fMinus x y else 0) :=
    fun x hx ↦ by
      have hm_dx : Measurable (fun y : ℝ ↦ dx x y) := by fun_prop
      have hm_p : Measurable (fun y : ℝ ↦ EuclideanGeometry.planarPoint (x 0 + dx x y) y) :=
        EuclideanGeometry.continuous_planarPoint.measurable.comp
          ((measurable_const.add hm_dx).prodMk measurable_id)
      have hm_m : Measurable (fun y : ℝ ↦ EuclideanGeometry.planarPoint (x 0 - dx x y) y) :=
        EuclideanGeometry.continuous_planarPoint.measurable.comp
          ((measurable_const.sub hm_dx).prodMk measurable_id)
      have hm_fP : Measurable (fPlus x) :=
        Measurable.ite (hBdry_meas.preimage hm_p)
          (measurable_const.mul (measurable_const.add hm_dx)) measurable_const
      have hm_fM : Measurable (fMinus x) :=
        Measurable.ite (hBdry_meas.preimage hm_m)
          (measurable_const.mul (measurable_const.sub hm_dx)) measurable_const
      let y₀ : ℝ := x 1
      have hagree : (fun y : ℝ ↦ if |y - x 1| < r then fPlus x y + fMinus x y else 0) =
          (Set.Ioo (y₀ - r) (y₀ + r)).indicator (fun y : ℝ ↦ fPlus x y + fMinus x y) := by
        ext y
        simp only [y₀, Set.indicator_apply, Set.mem_Ioo, abs_lt, sub_lt_iff_lt_add,
          lt_sub_iff_add_lt]
        split_ifs with h1 h2 h2 <;> try rfl
        · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · exfalso; exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      rw [hagree]
      refine (integrable_indicator_iff measurableSet_Ioo).mpr ?_
      refine IntegrableOn.mono_set (t := Set.Icc (y₀ - r) (y₀ + r)) ?_ Set.Ioo_subset_Icc_self
      have h1_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (y₀ - r) (y₀ + r)) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hbd_y : ∀ᵐ y ∂(MeasureTheory.volume.restrict (Set.Icc (y₀ - r) (y₀ + r))),
          ‖(fPlus x + fMinus x) y‖ ≤ 2 * (|x 0| + r) + 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
        have hdx_le : |dx x y| ≤ r := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
          exact ⟨hr.le, by nlinarith [sq_nonneg (y - x 1)]⟩
        have hsign_abs : |sign x| = 1 := by
          rcases hsign x hx with h | h <;> simp [h]
        have h1 : |fPlus x y| ≤ |x 0| + r := by
          dsimp only [fPlus]; split_ifs
          · rw [abs_mul, hsign_abs, one_mul]
            exact (abs_add_le _ _).trans (add_le_add le_rfl hdx_le)
          · rw [abs_zero]; positivity
        have h2 : |fMinus x y| ≤ |x 0| + r := by
          dsimp only [fMinus]; split_ifs
          · rw [abs_mul, abs_neg, hsign_abs, one_mul]
            exact (abs_sub _ _).trans (add_le_add le_rfl hdx_le)
          · rw [abs_zero]; positivity
        rw [Pi.add_apply, Real.norm_eq_abs]
        linarith [abs_add_le (fPlus x y) (fMinus x y)]
      have hmul := Integrable.bdd_mul (c := 2 * (|x 0| + r) + 2) h1_const
        (hm_fP.add hm_fM).aestronglyMeasurable hbd_y
      exact (by simpa only [IntegrableOn, Pi.add_apply, mul_one] using hmul :
        IntegrableOn (fun y : ℝ ↦ fPlus x y + fMinus x y) (Set.Icc (y₀ - r) (y₀ + r)))
  rw [MeasureTheory.integral_finsetSum _ fun x hx ↦ hint_x x hx]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  let y₀ : ℝ := x 1
  have hagree : (fun y : ℝ ↦ if |y - x 1| < r then fPlus x y + fMinus x y else 0) =
      (Set.Ioo (y₀ - r) (y₀ + r)).indicator (fun y : ℝ ↦ fPlus x y + fMinus x y) := by
    ext y; simp only [y₀, Set.indicator_apply, Set.mem_Ioo, abs_lt]
    split_ifs with h1 h2 h2 <;> try rfl
    · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · exfalso; exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  rw [hagree, MeasureTheory.integral_indicator measurableSet_Ioo]
  have hint_sub : IntegrableOn (fPlus x) (Set.Ioo (y₀ - r) (y₀ + r)) ∧
      IntegrableOn (fMinus x) (Set.Ioo (y₀ - r) (y₀ + r)) := by
    have hbd : ∀ f : ℝ → ℝ, Measurable f → (∀ y ∈ Set.Icc (y₀ - r) (y₀ + r), |f y| ≤ |x 0| + r) →
        IntegrableOn f (Set.Ioo (y₀ - r) (y₀ + r)) := fun f hmf hbf ↦ by
      refine IntegrableOn.mono_set ?_ Set.Ioo_subset_Icc_self
      have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (y₀ - r) (y₀ + r)) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have h2 := Integrable.bdd_mul (c := |x 0| + r) h1 hmf.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ by
          rw [Real.norm_eq_abs]; exact hbf y hy)
      exact (by simpa only [IntegrableOn, mul_one] using h2 :
        IntegrableOn f (Set.Icc (y₀ - r) (y₀ + r)))
    have hm_dx : Measurable (fun y : ℝ ↦ dx x y) := by fun_prop
    have hm_p : Measurable (fun y : ℝ ↦ EuclideanGeometry.planarPoint (x 0 + dx x y) y) :=
      EuclideanGeometry.continuous_planarPoint.measurable.comp
        ((measurable_const.add hm_dx).prodMk measurable_id)
    have hm_m : Measurable (fun y : ℝ ↦ EuclideanGeometry.planarPoint (x 0 - dx x y) y) :=
      EuclideanGeometry.continuous_planarPoint.measurable.comp
        ((measurable_const.sub hm_dx).prodMk measurable_id)
    have hm_fP : Measurable (fPlus x) :=
      Measurable.ite (hBdry_meas.preimage hm_p) (measurable_const.mul (measurable_const.add hm_dx))
        measurable_const
    have hm_fM : Measurable (fMinus x) :=
      Measurable.ite (hBdry_meas.preimage hm_m) (measurable_const.mul (measurable_const.sub hm_dx))
        measurable_const
    have hsign_abs : |sign x| = 1 := by rcases hsign x hx with h | h <;> simp [h]
    refine ⟨hbd _ hm_fP fun y hy ↦ ?_, hbd _ hm_fM fun y hy ↦ ?_⟩
    · have hdx_le : |dx x y| ≤ r := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
        exact ⟨hr.le, by nlinarith [sq_nonneg (y - x 1)]⟩
      dsimp only [fPlus]; split_ifs
      · rw [abs_mul, hsign_abs, one_mul]
        exact (abs_add_le _ _).trans (add_le_add le_rfl hdx_le)
      · rw [abs_zero]; positivity
    · have hdx_le : |dx x y| ≤ r := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
        exact ⟨hr.le, by nlinarith [sq_nonneg (y - x 1)]⟩
      dsimp only [fMinus]; split_ifs
      · rw [abs_mul, abs_neg, hsign_abs, one_mul]
        exact (abs_sub _ _).trans (add_le_add le_rfl hdx_le)
      · rw [abs_zero]; positivity
  rw [MeasureTheory.integral_add hint_sub.1 hint_sub.2]
  let φ : ℝ → ℝ := fun t ↦ y₀ + r * Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt φ (r * Real.cos t) t := fun t ↦
    ((Real.hasDerivAt_sin t).const_mul r).const_add y₀
  have himg1 : φ '' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) = Set.Ioo (y₀ - r) (y₀ + r) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hneg1 : (-1 : ℝ) = Real.sin (-(Real.pi / 2)) := by
        rw [Real.sin_neg, Real.sin_pi_div_two]
      have h1 : -1 < Real.sin t := by
        rw [hneg1]
        exact Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
          ⟨ht1.le, ht2.le⟩ ht1
      have h2 : Real.sin t < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.strictMonoOn_sin ⟨ht1.le, ht2.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ ht2
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hy1, hy2⟩
      have hu1 : -1 < (y - y₀) / r := (lt_div_iff₀ hr).mpr (by linarith)
      have hu2 : (y - y₀) / r < 1 := (div_lt_one hr).mpr (by linarith)
      refine ⟨Real.arcsin ((y - y₀) / r), ⟨Real.neg_pi_div_two_lt_arcsin.mpr hu1,
        Real.arcsin_lt_pi_div_two.mpr hu2⟩, ?_⟩
      rw [Real.sin_arcsin hu1.le hu2.le]; field_simp [hr.ne']; ring
  have himg2 : φ '' Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) = Set.Ioo (y₀ - r) (y₀ + r) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hsin : Real.sin t = Real.sin (Real.pi - t) := (Real.sin_pi_sub t).symm
      have hmem : Real.pi - t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, by linarith⟩
      have hneg1 : (-1 : ℝ) = Real.sin (-(Real.pi / 2)) := by
        rw [Real.sin_neg, Real.sin_pi_div_two]
      have h1 : -1 < Real.sin t := by
        rw [hsin, hneg1]
        exact Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
          ⟨hmem.1.le, hmem.2.le⟩ hmem.1
      have h2 : Real.sin t < 1 := by
        rw [hsin, ← Real.sin_pi_div_two]
        exact Real.strictMonoOn_sin ⟨hmem.1.le, hmem.2.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hmem.2
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hy1, hy2⟩
      have hu1 : -1 < (y - y₀) / r := (lt_div_iff₀ hr).mpr (by linarith)
      have hu2 : (y - y₀) / r < 1 := (div_lt_one hr).mpr (by linarith)
      refine ⟨Real.pi - Real.arcsin ((y - y₀) / r), ⟨?_, ?_⟩, ?_⟩
      · have hlt := Real.arcsin_lt_pi_div_two.mpr hu2; linarith
      · have hlt := Real.neg_pi_div_two_lt_arcsin.mpr hu1; linarith
      · rw [Real.sin_pi_sub, Real.sin_arcsin hu1.le hu2.le]; field_simp [hr.ne']; ring
  have hinj1 : Set.InjOn φ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := fun t₁ h₁ t₂ h₂ heq ↦
    Real.strictMonoOn_sin.injOn ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩
      (mul_left_cancel₀ hr.ne' (add_left_cancel heq))
  have hinj2 : Set.InjOn φ (Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) := fun t₁ h₁ t₂ h₂ heq ↦ by
    have hsin : Real.sin (Real.pi - t₁) = Real.sin (Real.pi - t₂) := by
      rw [Real.sin_pi_sub, Real.sin_pi_sub]
      exact mul_left_cancel₀ hr.ne' (add_left_cancel heq)
    have h1 := Real.strictMonoOn_sin.injOn
      ⟨by linarith [h₁.2], by linarith [h₁.1]⟩ ⟨by linarith [h₂.2], by linarith [h₂.1]⟩ hsin
    linarith
  have hI1 : ∫ y in Set.Ioo (y₀ - r) (y₀ + r), fPlus x y =
      ∫ t in (-(Real.pi / 2))..(Real.pi / 2),
        if BdryRel (arcPoint x r t) then sign x * (arcPoint x r t) 0 * (r * Real.cos t) else 0 := by
    rw [← himg1, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) hinj1 (fPlus x)]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
    have hdx_t : dx x (φ t) = r * Real.cos t := by
      dsimp only [dx, φ, y₀]
      have hsub : r ^ 2 - (x 1 + r * Real.sin t - x 1) ^ 2 = (r * Real.cos t) ^ 2 := by
        have htrig := Real.cos_sq_add_sin_sq t; linear_combination -r ^ 2 * htrig
      rw [hsub, Real.sqrt_sq (mul_nonneg hr.le hcos_pos.le)]
    have harc : EuclideanGeometry.planarPoint (x 0 + dx x (φ t)) (φ t) = arcPoint x r t := by
      rw [hdx_t]; ext i; fin_cases i <;>
        simp [φ, y₀, arcPoint_def, EuclideanGeometry.unitDir_apply_zero,
          EuclideanGeometry.unitDir_apply_one]
    have harc0 : x 0 + dx x (φ t) = (arcPoint x r t) 0 := by
      rw [← harc, EuclideanGeometry.planarPoint_apply_zero]
    rw [smul_eq_mul, abs_of_pos (mul_pos hr hcos_pos)]
    dsimp only [fPlus]
    rw [harc, harc0]
    split_ifs <;> ring
  have hI2 : ∫ y in Set.Ioo (y₀ - r) (y₀ + r), fMinus x y =
      ∫ t in (Real.pi / 2)..(3 * Real.pi / 2),
        if BdryRel (arcPoint x r t) then sign x * (arcPoint x r t) 0 * (r * Real.cos t) else 0 := by
    rw [← himg2, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) hinj2 (fMinus x)]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hcos_neg : Real.cos t < 0 := by
      have hmem : t - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hpos := Real.cos_pos_of_mem_Ioo hmem
      rw [Real.cos_sub_pi] at hpos; linarith
    have hdx_t : dx x (φ t) = -(r * Real.cos t) := by
      dsimp only [dx, φ, y₀]
      have hsub : r ^ 2 - (x 1 + r * Real.sin t - x 1) ^ 2 = (-(r * Real.cos t)) ^ 2 := by
        have htrig := Real.cos_sq_add_sin_sq t; linear_combination -r ^ 2 * htrig
      rw [hsub, Real.sqrt_sq (by nlinarith)]
    have harc : EuclideanGeometry.planarPoint (x 0 - dx x (φ t)) (φ t) = arcPoint x r t := by
      rw [hdx_t, sub_neg_eq_add]; ext i; fin_cases i <;>
        simp [φ, y₀, arcPoint_def, EuclideanGeometry.unitDir_apply_zero,
          EuclideanGeometry.unitDir_apply_one]
    have harc0 : x 0 - dx x (φ t) = (arcPoint x r t) 0 := by
      rw [← harc, EuclideanGeometry.planarPoint_apply_zero]
    rw [smul_eq_mul, abs_of_neg (mul_neg_of_pos_of_neg hr hcos_neg)]
    dsimp only [fMinus]
    rw [harc, harc0]
    split_ifs <;> ring
  let g_x : ℝ → ℝ := fun t ↦
    if BdryRel (arcPoint x r t) then sign x * (arcPoint x r t) 0 * (r * Real.cos t) else 0
  have hg_int : ∀ a₁ b₁ : ℝ, IntervalIntegrable g_x MeasureTheory.volume a₁ b₁ := by
    have hm_arc : Measurable (fun t : ℝ ↦ arcPoint x r t) := by
      simp_rw [arcPoint_def]
      exact ((continuous_const : Continuous fun _ : ℝ ↦ x).add
        ((continuous_const : Continuous fun _ : ℝ ↦ r).smul continuous_unitDir)).measurable
    have hm_g : Measurable g_x := Measurable.ite (hBdry_meas.preimage hm_arc)
      ((measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp
        hm_arc)).mul (measurable_const.mul Real.continuous_cos.measurable)) measurable_const
    have hsign_abs : |sign x| = 1 := by rcases hsign x hx with h | h <;> simp [h]
    have hbd : ∀ t : ℝ, ‖g_x t‖ ≤ (|x 0| + r) * r := fun t ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [g_x]
      split_ifs
      · have hrcos_abs : |r * Real.cos t| ≤ r := by
          rw [abs_mul, abs_of_pos hr]
          exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one t)
        have harc_abs : |(arcPoint x r t) 0| ≤ |x 0| + r := by
          rw [arcPoint_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            EuclideanGeometry.unitDir_apply_zero]
          exact (abs_add_le _ _).trans (add_le_add le_rfl hrcos_abs)
        rw [abs_mul, abs_mul, hsign_abs, one_mul]
        exact mul_le_mul harc_abs hrcos_abs (abs_nonneg _) (by positivity)
      · rw [abs_zero]; positivity
    have hg_le : ∀ u v : ℝ, u ≤ v → IntervalIntegrable g_x MeasureTheory.volume u v :=
      fun u v huv ↦ by
        have h1_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc u v) :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        have hmul := Integrable.bdd_mul (c := (|x 0| + r) * r) h1_const
          hm_g.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ hbd t)
        have hmul' : IntegrableOn g_x (Set.Icc u v) := by
          simpa only [IntegrableOn, mul_one] using hmul
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr hmul'
    intro a₁ b₁
    rcases le_total a₁ b₁ with h | h
    · exact hg_le a₁ b₁ h
    · exact (hg_le b₁ a₁ h).symm
  rw [hI1, hI2, intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)]
  have hper : Function.Periodic g_x (2 * Real.pi) := fun t ↦ by
    have harc_per : arcPoint x r (t + 2 * Real.pi) = arcPoint x r t := by
      simp [arcPoint_def, EuclideanGeometry.unitDir_add_two_pi]
    simp [g_x, harc_per, Real.cos_add_two_pi]
  have hshift : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
  rw [← hshift]
  simpa [zero_add] using hper.intervalIntegral_add_eq (-(Real.pi / 2)) 0

end FubiniSliceReduction

end Papers.arxiv_2512_05539
