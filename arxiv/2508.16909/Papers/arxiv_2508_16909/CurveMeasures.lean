module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifan Kang, Bingsong Long, Hairong Yuan,
   "Hypersonic similarity law for steady compressible Euler flows past slender bodies within the
   framework of Radon measure solutions", arXiv:2508.16909, https://arxiv.org/abs/2508.16909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.MeasureTheory.Measure.LocallyFiniteSigned
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2508_16909.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Weighted Curve Dirac, Circular Lebesgue, and Cone Surface Radon Measures

Weighted Dirac measures supported on finite $C^1$ curves and infinite epigraph boundaries, circular
Lebesgue and circular Dirac measures on the meridional half-plane $\mathbb{R}^2_+$, and
axisymmetric cone surface measures on $\mathbb{R}^3$ under standard Lean axioms.

## Main declarations

* Curve Dirac measures: `curveDiracFinite`, `graphArcMeasure`, `nonnegGraphDirac`,
  `weightedGraphDirac`, `integral_curveDiracFinite`, `integral_graphArcMeasure`,
  `integral_nonnegGraphDirac`, `integral_weightedGraphDirac`.
* Circular & surface measures: `halfPlane`, `circularLebesgue`, `rnDeriv_circularLebesgue`,
  `circularGraphArcMeasure`, `nonnegCircularGraphDirac`, `weightedCircularGraphDirac`,
  `circularDiracFinite`, `coneSurfaceMeasure3D`.

## Source correspondence

Corresponds to `arXiv:2508.16909v2` (`Main-v6.tex`):
- Sections 3.1–3.2 (`Main-v6.tex:423–431, 672–682`): `\label{df:2.1}`, `\label{df2.3}`.
- Sections 4.3–4.4 (`Main-v6.tex:1161–1172, 1418–1431`): `\label{circular Radon measure}`,
  `\label{circular Dirac measure}`, `\label{circular Radon measure under scaling}`,
  `\label{circular Dirac measure under scaling}`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16909

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### 3. Weighted curve Dirac, circular, and 3D cone surface Radon measures -/

section CurveAndCircularMeasures

/-- Multiplying a locally integrable function on $[0, \infty)$ by a continuous function on
$[0, \infty)$ preserves local integrability. -/
theorem locallyIntegrableOn_mul_continuousOn_Ici {w c : ℝ → ℝ}
    (hw : LocallyIntegrableOn w (Ici 0) volume) (hc : ContinuousOn c (Ici 0)) :
    LocallyIntegrableOn (fun x ↦ w x * c x) (Ici 0) volume := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]; intro K hK hKc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hc.mono hK)
  have hwK := hw.integrableOn_compact_subset hK hKc
  exact (hwK.norm.const_mul M).mono
    (hwK.aestronglyMeasurable.mul ((hc.mono hK).aestronglyMeasurable hKc.measurableSet))
    (ae_restrict_of_forall_mem hKc.measurableSet fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ((norm_nonneg _).trans (hM x hx)), Real.norm_eq_abs, abs_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM x hx) (abs_nonneg _))

/-- Continuity of the first component of `wedgeNormal τ b` on $[0, \infty)$. -/
theorem continuousOn_wedgeNormal_fst {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) (τ : ℝ) :
    ContinuousOn (fun x ↦ (wedgeNormal τ b x).1) (Ici 0) :=
  have hd := hb.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  (continuousOn_const.mul hd).div
    ((continuousOn_const.add (continuousOn_const.mul (hd.pow 2))).sqrt)
    fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Continuity of the second component of `wedgeNormal τ b` on $[0, \infty)$. -/
theorem continuousOn_wedgeNormal_snd {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) (τ : ℝ) :
    ContinuousOn (fun x ↦ (wedgeNormal τ b x).2) (Ici 0) :=
  have hd := hb.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul (hd.pow 2))).sqrt)
    fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Continuity of the first component of `wedgeScaledNormal b` on $[0, \infty)$. -/
theorem continuousOn_wedgeScaledNormal_fst {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    ContinuousOn (fun x ↦ (wedgeScaledNormal b x).1) (Ici 0) :=
  have hd := hb.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  hd.neg.div ((continuousOn_const.add (hd.pow 2)).sqrt)
    fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Continuity of the second component of `wedgeScaledNormal b` on $[0, \infty)$. -/
theorem continuousOn_wedgeScaledNormal_snd {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    ContinuousOn (fun x ↦ (wedgeScaledNormal b x).2) (Ici 0) :=
  have hd := hb.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  continuousOn_const.div ((continuousOn_const.add (hd.pow 2)).sqrt)
    fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma withDensity_Iio_zero (f : ℝ → ℝ≥0∞) :
    ((volume.restrict (Ici (0 : ℝ))).withDensity f) (Iio 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Iio (0 : ℝ) ∩ Ici 0 = ∅ by ext x; simp [not_le]]; simp

private lemma setLIntegral_ofReal_lt_top_of_continuousOn {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} {K : Set α} (hK : IsCompact K) (hKm : MeasurableSet K)
    (hKμ : μ K < ⊤) {f : α → ℝ} (hf : ContinuousOn f K) :
    ∫⁻ x in K, ENNReal.ofReal (f x) ∂μ < ⊤ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  refine (setLIntegral_mono' hKm fun x hx ↦ ENNReal.ofReal_mono
    ((le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using hM x hx))).trans_lt ?_
  rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKμ

/-- A density `ENNReal.ofReal (f t)` for an `Icc 0 T`-integrable function is finite. -/
theorem isFiniteMeasure_withDensity_ofReal_Icc {f : ℝ → ℝ} {T : ℝ}
    (hf : IntegrableOn f (Icc 0 T) volume) :
    IsFiniteMeasure ((volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (f t)) :=
  ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun t ↦ by
      simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_mono (le_abs_self (f t))).trans_lt hf.2⟩

/-- Weighted Dirac measure $w_L \delta_L$ supported on $t \mapsto (x_c(t), y_c(t))$ on $[0, T]$. -/
def curveDiracFinite (x_c y_c w : ℝ → ℝ) (T : ℝ)
    (hw : IntegrableOn (fun t ↦
      w t * Real.sqrt (derivWithin x_c (Icc 0 T) t ^ 2 + derivWithin y_c (Icc 0 T) t ^ 2))
      (Icc 0 T) volume) : LocallyFiniteSignedMeasure (ℝ × ℝ) :=
  let speed (t : ℝ) : ℝ :=
    Real.sqrt (derivWithin x_c (Icc 0 T) t ^ 2 + derivWithin y_c (Icc 0 T) t ^ 2)
  have _ := isFiniteMeasure_withDensity_ofReal_Icc hw
  have _ := isFiniteMeasure_withDensity_ofReal_Icc hw.neg
  have _ := Measure.isFiniteMeasure_map
    ((volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (w t * speed t))
    (fun t ↦ (x_c t, y_c t))
  have _ := Measure.isFiniteMeasure_map
    ((volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (-(w t * speed t)))
    (fun t ↦ (x_c t, y_c t))
  LocallyFiniteSignedMeasure.ofMeasureSub
    (Measure.map (fun t ↦ (x_c t, y_c t))
      ((volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (w t * speed t)))
    (Measure.map (fun t ↦ (x_c t, y_c t))
      ((volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (-(w t * speed t))))

private lemma integrableOn_toReal_ofReal_mul {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s volume) (hg : AEStronglyMeasurable g (volume.restrict s))
    {C : ℝ} (hC : ∀ᵐ t ∂(volume.restrict s), ‖g t‖ ≤ C) :
    IntegrableOn (fun t ↦ (ENNReal.ofReal (f t)).toReal * g t) s volume :=
  (hf.norm.mono hf.aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_abs]
      rcases le_total 0 (f t) with h | h
      · rw [ENNReal.toReal_ofReal h]; exact le_abs_self _
      · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero]; exact abs_nonneg _)).mul_bdd hg hC

/-- `curveDiracFinite` integrates against the arc-length interval integral on $[0, T]$. -/
theorem integral_curveDiracFinite {x_c y_c w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hx : ContDiffOn ℝ 1 x_c (Icc 0 T)) (hy : ContDiffOn ℝ 1 y_c (Icc 0 T))
    (hw : IntegrableOn (fun t ↦
      w t * Real.sqrt (derivWithin x_c (Icc 0 T) t ^ 2 + derivWithin y_c (Icc 0 T) t ^ 2))
      (Icc 0 T) volume)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (curveDiracFinite x_c y_c w T hw).integral φ =
      ∫ t in (0 : ℝ)..T, w t * φ (x_c t, y_c t) *
        Real.sqrt (derivWithin x_c (Icc 0 T) t ^ 2 + derivWithin y_c (Icc 0 T) t ^ 2) := by
  set speed : ℝ → ℝ := fun t ↦
    Real.sqrt (derivWithin x_c (Icc 0 T) t ^ 2 + derivWithin y_c (Icc 0 T) t ^ 2)
  set γc : ℝ → ℝ × ℝ := fun t ↦ (x_c t, y_c t)
  set μp := (volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (w t * speed t)
  set μn := (volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (-(w t * speed t))
  have _ := isFiniteMeasure_withDensity_ofReal_Icc hw
  have _ := isFiniteMeasure_withDensity_ofReal_Icc hw.neg
  have _ := Measure.isFiniteMeasure_map μp γc
  have _ := Measure.isFiniteMeasure_map μn γc
  have hγ_cont : ContinuousOn γc (Icc 0 T) := hx.continuousOn.prodMk hy.continuousOn
  have hγ_aem := hγ_cont.aemeasurable measurableSet_Icc (μ := volume)
  have hsub : (curveDiracFinite x_c y_c w T hw).integral φ =
      ∫ p, φ p ∂(μp.map γc) - ∫ p, φ p ∂(μn.map γc) :=
    LocallyFiniteSignedMeasure.integral_ofMeasureSub
      (hφ.integrable_of_hasCompactSupport hφc) (hφ.integrable_of_hasCompactSupport hφc)
  have hwn : IntegrableOn (fun t ↦ -(w t * speed t)) (Icc 0 T) volume := hw.neg
  rw [hsub, integral_map (hγ_aem.mono_ac (withDensity_absolutelyContinuous _ _))
    hφ.aestronglyMeasurable, integral_map (hγ_aem.mono_ac (withDensity_absolutelyContinuous _ _))
    hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hwn.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hφγ_m : AEStronglyMeasurable (fun t ↦ φ (γc t)) (volume.restrict (Icc 0 T)) :=
    (hφ.comp_continuousOn hγ_cont).aestronglyMeasurable measurableSet_Icc
  have hip := integrableOn_toReal_ofReal_mul hw hφγ_m (ae_of_all _ fun t ↦ hC (γc t))
  have hin := integrableOn_toReal_ofReal_mul hwn hφγ_m (ae_of_all _ fun t ↦ hC (γc t))
  simp only [smul_eq_mul]
  rw [← MeasureTheory.integral_sub hip hin, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rcases le_total 0 (w t * speed t) with h | h
  · simp [ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), γc, speed]; ring
  · simp [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_ofReal (neg_nonneg.mpr h), γc, speed]; ring

/-- Arc-length Radon measure $\delta_{y = g(x)}$ on the graph $\{(x, g(x)) \mid x \ge 0\}$. -/
def graphArcMeasure (g : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (fun x : ℝ ↦ (x, g x))
    ((volume.restrict (Ici 0)).withDensity fun x ↦
      ENNReal.ofReal (Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)))
theorem graphArcMeasure_def (g : ℝ → ℝ) :
    graphArcMeasure g = Measure.map (fun x : ℝ ↦ (x, g x))
      ((volume.restrict (Ici 0)).withDensity fun x ↦
        ENNReal.ofReal (Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))) := rfl
instance instSFiniteGraphArcMeasure (g : ℝ → ℝ) : SFinite (graphArcMeasure g) := by
  rw [graphArcMeasure_def]; infer_instance

private lemma aemeasurable_graph_arcBase {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    AEMeasurable (fun x : ℝ ↦ (x, g x))
      ((volume.restrict (Ici 0)).withDensity fun x ↦
        ENNReal.ofReal (Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))) :=
  ((continuousOn_id.prodMk hg).aemeasurable measurableSet_Ici).mono_ac
    (withDensity_absolutelyContinuous _ _)
private lemma continuousOn_arc_factor {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0)) :
    ContinuousOn (fun x ↦ Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)) (Ici 0) :=
  (continuousOn_const.add ((hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).pow 2)).sqrt
private lemma aemeasurable_arc_factor {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0)) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)))
      (volume.restrict (Ici 0)) :=
  ((continuousOn_arc_factor hg).aemeasurable measurableSet_Ici).ennreal_ofReal

/-- `graphArcMeasure g` is finite on compact sets whenever `g` is $C^1$ on $[0, \infty)$. -/
theorem isFiniteMeasureOnCompacts_graphArcMeasure {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0)) :
    IsFiniteMeasureOnCompacts (graphArcMeasure g) := by
  refine ⟨fun K hK ↦ ?_⟩
  rw [graphArcMeasure_def,
    Measure.map_apply_of_aemeasurable (aemeasurable_graph_arcBase hg.continuousOn) hK.measurableSet]
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  have hsub : (fun x : ℝ ↦ (x, g x)) ⁻¹' K ⊆ Icc 0 (max R 0) ∪ Iio 0 := fun x hx ↦ by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨(x, g x), hx, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact Or.inl ⟨hx0, (le_abs_self x).trans (hmem.trans (le_max_left R 0))⟩
    · exact Or.inr hx0
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [withDensity_Iio_zero, add_zero, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr Icc_subset_Ici_self]
  exact setLIntegral_ofReal_lt_top_of_continuousOn isCompact_Icc measurableSet_Icc
    isCompact_Icc.measure_lt_top ((continuousOn_arc_factor hg).mono Icc_subset_Ici_self)

/-- `graphArcMeasure g` is supported on `epigraphBoundary g` for continuous `g` on $[0, \infty)$. -/
theorem graphArcMeasure_compl_epigraphBoundary {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    graphArcMeasure g (epigraphBoundary g)ᶜ = 0 := by
  rw [graphArcMeasure_def, Measure.map_apply_of_aemeasurable (aemeasurable_graph_arcBase hg)
    (measurableSet_epigraphBoundary hg).compl,
    show (fun x : ℝ ↦ (x, g x)) ⁻¹' (epigraphBoundary g)ᶜ = Iio 0 by ext x; simp [not_le]]
  exact withDensity_Iio_zero _

/-- Almost every point with respect to `graphArcMeasure g` lies on `epigraphBoundary g`. -/
theorem ae_mem_epigraphBoundary_graphArcMeasure {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    ∀ᵐ p ∂graphArcMeasure g, p ∈ epigraphBoundary g :=
  ae_iff.mpr (graphArcMeasure_compl_epigraphBoundary hg)

/-- Any locally integrable `w` on $[0, \infty)$ lifts to `LocallyIntegrable (p ↦ w p.1)` against
`graphArcMeasure g`. -/
theorem locallyIntegrable_fst_graphArcMeasure {g w : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hw : LocallyIntegrableOn w (Ici 0) volume) :
    LocallyIntegrable (fun p : ℝ × ℝ ↦ w p.1) (graphArcMeasure g) := by
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  set R' : ℝ := max R 0
  set μ₀ : Measure ℝ := (volume.restrict (Ici 0)).withDensity fun x ↦
    ENNReal.ofReal (Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))
  have hmap : AEMeasurable (fun x : ℝ ↦ (x, g x)) μ₀ := aemeasurable_graph_arcBase hg.continuousOn
  have hw_Icc : IntegrableOn w (Icc 0 R') volume :=
    hw.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := R')).exists_bound_of_continuousOn
    ((continuousOn_arc_factor hg).mono Icc_subset_Ici_self)
  have hw_comp_aem : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1) (graphArcMeasure g) := by
    have hfst : Measure.map Prod.fst (graphArcMeasure g) = μ₀ := by
      rw [graphArcMeasure_def,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmap]
      simp [Function.comp_def]
    have hw_μ₀ : AEStronglyMeasurable w μ₀ :=
      hw.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
    have hmk : w =ᵐ[Measure.map Prod.fst (graphArcMeasure g)] hw_μ₀.mk w :=
      hfst.symm ▸ hw_μ₀.ae_eq_mk
    exact (hw_μ₀.stronglyMeasurable_mk.comp_measurable measurable_fst).aestronglyMeasurable.congr
      ((ae_of_ae_map measurable_fst.aemeasurable hmk).mono fun _ h ↦ h.symm)
  refine ⟨hw_comp_aem.restrict, ?_⟩
  have hSm : MeasurableSet (Icc 0 R' ×ˢ univ : Set (ℝ × ℝ)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hsub' : K ∩ epigraphBoundary g ⊆ Icc 0 R' ×ˢ univ := by
    rintro ⟨x, y⟩ ⟨hxy, hx0, _⟩
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨(x, y), hxy, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact ⟨⟨hx0, (le_abs_self x).trans (hmem.trans (le_max_left R 0))⟩, mem_univ _⟩
  have hle_lint : ∫⁻ p in K, ‖w p.1‖ₑ ∂graphArcMeasure g ≤ ∫⁻ x in Icc 0 R', ‖w x‖ₑ ∂μ₀ := by
    have hEqK : ∫⁻ p in K, ‖w p.1‖ₑ ∂graphArcMeasure g =
        ∫⁻ p in K ∩ epigraphBoundary g, ‖w p.1‖ₑ ∂graphArcMeasure g :=
      setLIntegral_congr ((ae_mem_epigraphBoundary_graphArcMeasure hg.continuousOn).mono
        fun p hp ↦ ⟨fun h ↦ ⟨h, hp⟩, fun h ↦ h.1⟩)
    refine (hEqK.trans_le (lintegral_mono_set hsub')).trans_eq ?_
    rw [← lintegral_indicator hSm, graphArcMeasure_def,
      lintegral_map' (hw_comp_aem.eNorm.indicator hSm) hmap,
      show (fun x : ℝ ↦ (Icc 0 R' ×ˢ univ : Set (ℝ × ℝ)).indicator
          (fun p : ℝ × ℝ ↦ ‖w p.1‖ₑ) (x, g x)) = (Icc 0 R').indicator (fun x ↦ ‖w x‖ₑ) by
        ext x; by_cases hx : x ∈ Icc 0 R' <;> simp [hx],
      lintegral_indicator measurableSet_Icc]
  refine hle_lint.trans_lt ?_
  rw [show μ₀ = (volume.restrict (Ici 0)).withDensity fun x ↦
      ENNReal.ofReal (Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)) from rfl,
    restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr Icc_subset_Ici_self,
    lintegral_withDensity_eq_lintegral_mul₀
      ((aemeasurable_arc_factor hg).mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl))
      hw_Icc.aestronglyMeasurable.eNorm]
  have hbd : ∫⁻ x in Icc 0 R', ENNReal.ofReal (Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)) *
      ‖w x‖ₑ ≤ ∫⁻ x in Icc 0 R', ENNReal.ofReal M * ‖w x‖ₑ :=
    setLIntegral_mono' measurableSet_Icc fun x hx ↦ mul_le_mul_left (ENNReal.ofReal_mono <| by
      have h := hM x hx; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h; exact h) _
  refine hbd.trans_lt ?_
  rw [lintegral_const_mul'' _ hw_Icc.aestronglyMeasurable.eNorm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw_Icc.2

/-- Nonnegative weighted graph Dirac measure $w(x)\,\delta_{y = g(x)}$ on $\mathbb{R}^2$. -/
def nonnegGraphDirac (g w : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (graphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal (w p.1)
theorem nonnegGraphDirac_def (g w : ℝ → ℝ) :
    nonnegGraphDirac g w = (graphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal (w p.1) := rfl

/-- Signed weighted graph Dirac measure $w(x)\,\delta_{y = g(x)}$ on $\mathbb{R}^2$. -/
def weightedGraphDirac (g w : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hw : LocallyIntegrableOn w (Ici 0) volume) : LocallyFiniteSignedMeasure (ℝ × ℝ) :=
  LocallyFiniteSignedMeasure.withDensity (graphArcMeasure g) (fun p ↦ w p.1)
    (locallyIntegrable_fst_graphArcMeasure hg hw)
theorem weightedGraphDirac_def (g w : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hw : LocallyIntegrableOn w (Ici 0) volume) :
    weightedGraphDirac g w hg hw = LocallyFiniteSignedMeasure.withDensity (graphArcMeasure g)
      (fun p ↦ w p.1) (locallyIntegrable_fst_graphArcMeasure hg hw) := rfl

/-- Integral of a continuous function against `graphArcMeasure g`. -/
theorem integral_graphArcMeasure {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    ∫ p, φ p ∂graphArcMeasure g =
      ∫ x in Ici 0, φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) := by
  rw [graphArcMeasure_def, integral_map (aemeasurable_graph_arcBase hg.continuousOn)
    hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_arc_factor hg)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
  simp [smul_eq_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]

/-- Integral of a continuous compactly supported test function against `weightedGraphDirac`. -/
theorem integral_weightedGraphDirac {g w : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hw : LocallyIntegrableOn w (Ici 0) volume)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (weightedGraphDirac g w hg hw).integral φ =
      ∫ x in Ici 0, w x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) := by
  rw [weightedGraphDirac_def, LocallyFiniteSignedMeasure.integral_withDensity _ _ hφ hφc]
  have hw_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1 * φ p) (graphArcMeasure g) :=
    (locallyIntegrable_fst_graphArcMeasure hg hw).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  rw [graphArcMeasure_def, integral_map (aemeasurable_graph_arcBase hg.continuousOn) hw_m,
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_arc_factor hg)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]; ring

/-- Integral against `nonnegGraphDirac` when `w ≥ 0` on $[0, \infty)$. -/
theorem integral_nonnegGraphDirac {g w : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hw : LocallyIntegrableOn w (Ici 0) volume) (hw0 : ∀ x ≥ 0, 0 ≤ w x)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ p, φ p ∂nonnegGraphDirac g w =
      ∫ x in Ici 0, w x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) := by
  have hae : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (-w p.1)) (graphArcMeasure g) :=
    ((locallyIntegrable_fst_graphArcMeasure hg hw).aestronglyMeasurable.aemeasurable.neg
      |>.ennreal_ofReal)
  have hneg : (weightedGraphDirac g w hg hw).negPart = 0 := by
    rw [weightedGraphDirac_def, LocallyFiniteSignedMeasure.negPart_withDensity,
      withDensity_eq_zero_iff hae]
    exact (ae_mem_epigraphBoundary_graphArcMeasure hg.continuousOn).mono fun p hp ↦
      ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hw0 p.1 hp.1))
  have h := integral_weightedGraphDirac hg hw hφ hφc
  rw [LocallyFiniteSignedMeasure.integral_def, show (weightedGraphDirac g w hg hw).posPart =
    nonnegGraphDirac g w from rfl, hneg, integral_zero_measure, sub_zero] at h
  exact h

/-- `nonnegGraphDirac g w` is finite on compacts whenever `g` is $C^1$ and `w` is locally
integrable on $[0, \infty)$. -/
theorem isFiniteMeasureOnCompacts_nonnegGraphDirac {g w : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hw : LocallyIntegrableOn w (Ici 0) volume) :
    IsFiniteMeasureOnCompacts (nonnegGraphDirac g w) :=
  (weightedGraphDirac g w hg hw).isFinite_pos

/-- Upper half-plane $\mathbb{R}^2_+ = \{(x, r) \mid x \in \mathbb{R},\; r \ge 0\}$. -/
def halfPlane : Set (ℝ × ℝ) := univ ×ˢ Ici 0
theorem halfPlane_def : halfPlane = univ ×ˢ Ici 0 := rfl
@[simp, grind =] theorem mem_halfPlane {p : ℝ × ℝ} : p ∈ halfPlane ↔ 0 ≤ p.2 := by
  simp [halfPlane_def]

/-- Circular Lebesgue measure $\mathcal{L}_{as}^2 = r\,\mathrm{d}x\,\mathrm{d}r$ on
$\mathbb{R}^2_+$. -/
def circularLebesgue : Measure (ℝ × ℝ) :=
  (volume.restrict halfPlane).withDensity fun p ↦ ENNReal.ofReal p.2
theorem circularLebesgue_def :
    circularLebesgue = (volume.restrict halfPlane).withDensity fun p ↦ ENNReal.ofReal p.2 := rfl
instance instSFiniteCircularLebesgue : SFinite circularLebesgue := by
  rw [circularLebesgue_def]; infer_instance
instance instIsFiniteMeasureOnCompactsCircularLebesgue :
    IsFiniteMeasureOnCompacts circularLebesgue :=
  ⟨fun K hK ↦ by
    rw [circularLebesgue_def, withDensity_apply _ hK.measurableSet,
      Measure.restrict_restrict hK.measurableSet]
    exact (lintegral_mono_set inter_subset_left).trans_lt
      (setLIntegral_ofReal_lt_top_of_continuousOn hK hK.measurableSet hK.measure_lt_top
        continuous_snd.continuousOn)⟩
instance instSigmaFiniteCircularLebesgue : SigmaFinite circularLebesgue := inferInstance

/-- Integral against `circularLebesgue` equals $\int_{\mathbb{R}^2_+} r \varphi(x, r)\,dx\,dr$. -/
theorem integral_circularLebesgue (φ : ℝ × ℝ → ℝ) :
    ∫ p, φ p ∂circularLebesgue = ∫ p in halfPlane, p.2 * φ p := by
  rw [circularLebesgue_def, integral_withDensity_eq_integral_toReal_smul
    continuous_snd.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ici) fun p hp ↦ ?_
  simp [smul_eq_mul, ENNReal.toReal_ofReal hp.2]

/-- Radon–Nikodym derivative $\mathrm{d}\mathcal{L}_{as}^2 / \mathrm{d}(\mathcal{L}^2 \mres
\mathbb{R}^2_+) = r$. -/
theorem rnDeriv_circularLebesgue :
    circularLebesgue.rnDeriv (volume.restrict halfPlane) =ᵐ[volume.restrict halfPlane]
      fun p ↦ ENNReal.ofReal p.2 :=
  Measure.rnDeriv_withDensity (volume.restrict halfPlane) continuous_snd.measurable.ennreal_ofReal

/-- Circular arc-length measure $\delta_{\Gamma_{as}}$ with density $r$. -/
def circularGraphArcMeasure (g : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (graphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal p.2
theorem circularGraphArcMeasure_def (g : ℝ → ℝ) :
    circularGraphArcMeasure g = (graphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal p.2 := rfl
instance instSFiniteCircularGraphArcMeasure (g : ℝ → ℝ) : SFinite (circularGraphArcMeasure g) := by
  rw [circularGraphArcMeasure_def]; infer_instance

/-- `circularGraphArcMeasure g` is finite on compacts whenever `g` is $C^1$ on $[0, \infty)$. -/
theorem isFiniteMeasureOnCompacts_circularGraphArcMeasure {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) : IsFiniteMeasureOnCompacts (circularGraphArcMeasure g) := by
  have _ := isFiniteMeasureOnCompacts_graphArcMeasure hg
  refine ⟨fun K hK ↦ ?_⟩
  rw [circularGraphArcMeasure_def, withDensity_apply _ hK.measurableSet]
  exact setLIntegral_ofReal_lt_top_of_continuousOn hK hK.measurableSet hK.measure_lt_top
    continuous_snd.continuousOn

/-- Radon–Nikodym derivative $\mathrm{d}\delta_{\Gamma_{as}} / \mathrm{d}\delta_\Gamma = r$. -/
theorem rnDeriv_circularGraphArcMeasure {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0)) :
    (circularGraphArcMeasure g).rnDeriv (graphArcMeasure g) =ᵐ[graphArcMeasure g]
      fun p ↦ ENNReal.ofReal p.2 := by
  have _ := isFiniteMeasureOnCompacts_graphArcMeasure hg
  exact Measure.rnDeriv_withDensity (graphArcMeasure g) continuous_snd.measurable.ennreal_ofReal

/-- Nonnegative weighted circular graph Dirac measure $w(x)\,\delta_{\Gamma_{as}}$. -/
def nonnegCircularGraphDirac (g w : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (circularGraphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal (w p.1)
theorem nonnegCircularGraphDirac_def (g w : ℝ → ℝ) :
    nonnegCircularGraphDirac g w =
      (circularGraphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal (w p.1) := rfl

/-- Any locally integrable `w` on $[0, \infty)$ lifts to `LocallyIntegrable (p ↦ w p.1)` against
`circularGraphArcMeasure g`. -/
theorem locallyIntegrable_fst_circularGraphArcMeasure {g w : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hw : LocallyIntegrableOn w (Ici 0) volume) :
    LocallyIntegrable (fun p : ℝ × ℝ ↦ w p.1) (circularGraphArcMeasure g) := by
  have hw_arc := locallyIntegrable_fst_graphArcMeasure hg hw
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  have hwK := hw_arc.integrableOn_isCompact hK
  refine ⟨by
    rw [circularGraphArcMeasure_def, restrict_withDensity hK.measurableSet]
    exact hwK.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _), ?_⟩
  rw [HasFiniteIntegral, circularGraphArcMeasure_def, restrict_withDensity hK.measurableSet,
    lintegral_withDensity_eq_lintegral_mul₀ continuous_snd.measurable.ennreal_ofReal.aemeasurable
      hwK.aestronglyMeasurable.eNorm]
  refine (setLIntegral_mono' hK.measurableSet fun p hp ↦ mul_le_mul_left (ENNReal.ofReal_mono <|
    (le_abs_self p.2).trans (by simpa [Real.norm_eq_abs] using hM p hp)) _).trans_lt ?_
  rw [lintegral_const_mul'' _ hwK.aestronglyMeasurable.eNorm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwK.2

/-- Signed weighted circular graph Dirac measure $w(x)\,\delta_{\Gamma_{as}}$. -/
def weightedCircularGraphDirac (g w : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hw : LocallyIntegrableOn w (Ici 0) volume) : LocallyFiniteSignedMeasure (ℝ × ℝ) :=
  LocallyFiniteSignedMeasure.withDensity (circularGraphArcMeasure g) (fun p ↦ w p.1)
    (locallyIntegrable_fst_circularGraphArcMeasure hg hw)
theorem weightedCircularGraphDirac_def (g w : ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hw : LocallyIntegrableOn w (Ici 0) volume) :
    weightedCircularGraphDirac g w hg hw =
      LocallyFiniteSignedMeasure.withDensity (circularGraphArcMeasure g) (fun p ↦ w p.1)
        (locallyIntegrable_fst_circularGraphArcMeasure hg hw) := rfl

/-- `nonnegCircularGraphDirac g w` is finite on compacts. -/
theorem isFiniteMeasureOnCompacts_nonnegCircularGraphDirac {g w : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hw : LocallyIntegrableOn w (Ici 0) volume) :
    IsFiniteMeasureOnCompacts (nonnegCircularGraphDirac g w) :=
  (weightedCircularGraphDirac g w hg hw).isFinite_pos

/-- Integral against `weightedCircularGraphDirac` when `g ≥ 0` on $[0, \infty)$. -/
theorem integral_weightedCircularGraphDirac {g w : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hg0 : ∀ x ≥ 0, 0 ≤ g x) (hw : LocallyIntegrableOn w (Ici 0) volume)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (weightedCircularGraphDirac g w hg hw).integral φ =
      ∫ x in Ici 0, g x * w x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) := by
  have hwg : LocallyIntegrableOn (fun x ↦ g x * w x) (Ici 0) volume := by
    simpa [mul_comm] using locallyIntegrableOn_mul_continuousOn_Ici hw hg.continuousOn
  have hmem := ae_mem_epigraphBoundary_graphArcMeasure hg.continuousOn
  have hw_aem : AEMeasurable (fun p : ℝ × ℝ ↦ w p.1) (graphArcMeasure g) :=
    (locallyIntegrable_fst_graphArcMeasure hg hw).aestronglyMeasurable.aemeasurable
  have hwn_aem : AEMeasurable (fun p : ℝ × ℝ ↦ -w p.1) (graphArcMeasure g) := hw_aem.neg
  have heq : weightedCircularGraphDirac g w hg hw =
      weightedGraphDirac g (fun x ↦ g x * w x) hg hwg := by
    ext1
    · change ((graphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal p.2).withDensity
          (fun p ↦ ENNReal.ofReal (w p.1)) =
        (graphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal (g p.1 * w p.1)
      rw [← withDensity_mul₀ continuous_snd.measurable.ennreal_ofReal.aemeasurable
        hw_aem.ennreal_ofReal]
      exact withDensity_congr_ae (hmem.mono fun p hp ↦ by
        simp only [Pi.mul_apply, hp.2, ← ENNReal.ofReal_mul (hg0 p.1 hp.1)])
    · change ((graphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal p.2).withDensity
          (fun p ↦ ENNReal.ofReal (-w p.1)) =
        (graphArcMeasure g).withDensity fun p ↦ ENNReal.ofReal (-(g p.1 * w p.1))
      rw [← withDensity_mul₀ continuous_snd.measurable.ennreal_ofReal.aemeasurable
        hwn_aem.ennreal_ofReal]
      exact withDensity_congr_ae (hmem.mono fun p hp ↦ by
        simp only [Pi.mul_apply, hp.2, ← ENNReal.ofReal_mul (hg0 p.1 hp.1), mul_neg])
  rw [heq, integral_weightedGraphDirac hg hwg hφ hφc]

/-- Integral against `nonnegCircularGraphDirac` when `g ≥ 0` and `w ≥ 0` on $[0, \infty)$. -/
theorem integral_nonnegCircularGraphDirac {g w : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hg0 : ∀ x ≥ 0, 0 ≤ g x) (hw : LocallyIntegrableOn w (Ici 0) volume)
    (hw0 : ∀ x ≥ 0, 0 ≤ w x) {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ p, φ p ∂nonnegCircularGraphDirac g w =
      ∫ x in Ici 0, g x * w x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) := by
  have hae : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (-w p.1)) (circularGraphArcMeasure g) :=
    (locallyIntegrable_fst_circularGraphArcMeasure hg hw).aestronglyMeasurable.aemeasurable.neg
      |>.ennreal_ofReal
  have hneg : (weightedCircularGraphDirac g w hg hw).negPart = 0 := by
    rw [weightedCircularGraphDirac_def, LocallyFiniteSignedMeasure.negPart_withDensity,
      withDensity_eq_zero_iff hae]
    exact (ae_iff.mpr (withDensity_absolutelyContinuous _ _
      (graphArcMeasure_compl_epigraphBoundary hg.continuousOn))).mono fun p hp ↦
        ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hw0 p.1 hp.1))
  have h := integral_weightedCircularGraphDirac hg hg0 hw hφ hφc
  rw [LocallyFiniteSignedMeasure.integral_def,
    show (weightedCircularGraphDirac g w hg hw).posPart = nonnegCircularGraphDirac g w from rfl,
    hneg, integral_zero_measure, sub_zero] at h
  exact h

/-- Weighted circular Dirac measure $w_L \delta_{L_{as}}$ on $[0, T]$. -/
def circularDiracFinite (x_c r_c w : ℝ → ℝ) (T : ℝ)
    (hw : IntegrableOn (fun t ↦
      (r_c t * w t) * Real.sqrt (derivWithin x_c (Icc 0 T) t ^ 2 + derivWithin r_c (Icc 0 T) t ^ 2))
      (Icc 0 T) volume) : LocallyFiniteSignedMeasure (ℝ × ℝ) :=
  curveDiracFinite x_c r_c (fun t ↦ r_c t * w t) T hw

/-- Evaluation of `circularDiracFinite` on a continuous compactly supported test function. -/
theorem integral_circularDiracFinite {x_c r_c w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hx : ContDiffOn ℝ 1 x_c (Icc 0 T)) (hr : ContDiffOn ℝ 1 r_c (Icc 0 T))
    (hw : IntegrableOn (fun t ↦
      (r_c t * w t) * Real.sqrt (derivWithin x_c (Icc 0 T) t ^ 2 + derivWithin r_c (Icc 0 T) t ^ 2))
      (Icc 0 T) volume)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (circularDiracFinite x_c r_c w T hw).integral φ =
      ∫ t in (0 : ℝ)..T, r_c t * w t * φ (x_c t, r_c t) *
        Real.sqrt (derivWithin x_c (Icc 0 T) t ^ 2 + derivWithin r_c (Icc 0 T) t ^ 2) :=
  integral_curveDiracFinite hT hx hr hw hφ hφc

/-- Three-dimensional axisymmetric cone surface measure $\delta_\Gamma$. -/
def coneSurfaceMeasure3D (f : ℝ → ℝ) : Measure (ℝ × ℝ × ℝ) :=
  Measure.map (fun q : ℝ × ℝ ↦ (q.1, f q.1 * Real.cos q.2, f q.1 * Real.sin q.2))
    (((volume.restrict (Ici 0)).withDensity fun x ↦
        ENNReal.ofReal (f x * Real.sqrt (1 + derivWithin f (Ici 0) x ^ 2))).prod
      (volume.restrict (Ioc (-Real.pi) Real.pi)))
theorem coneSurfaceMeasure3D_def (f : ℝ → ℝ) :
    coneSurfaceMeasure3D f =
      Measure.map (fun q : ℝ × ℝ ↦ (q.1, f q.1 * Real.cos q.2, f q.1 * Real.sin q.2))
        (((volume.restrict (Ici 0)).withDensity fun x ↦
            ENNReal.ofReal (f x * Real.sqrt (1 + derivWithin f (Ici 0) x ^ 2))).prod
          (volume.restrict (Ioc (-Real.pi) Real.pi))) := rfl
instance instSFiniteConeSurfaceMeasure3D (f : ℝ → ℝ) : SFinite (coneSurfaceMeasure3D f) := by
  rw [coneSurfaceMeasure3D_def]; infer_instance

/-- `coneSurfaceMeasure3D f` is finite on compact sets whenever `f` is $C^1$ on $[0, \infty)$. -/
theorem isFiniteMeasureOnCompacts_coneSurfaceMeasure3D {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) : IsFiniteMeasureOnCompacts (coneSurfaceMeasure3D f) := by
  refine ⟨fun K hK ↦ ?_⟩
  set μx : Measure ℝ := (volume.restrict (Ici 0)).withDensity fun x ↦
    ENNReal.ofReal (f x * Real.sqrt (1 + derivWithin f (Ici 0) x ^ 2))
  set μθ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  set Φ : ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1, f q.1 * Real.cos q.2, f q.1 * Real.sin q.2)
  have hf_comp : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1) (Ici 0 ×ˢ univ) :=
    hf.continuousOn.comp continuous_fst.continuousOn (fun q (hq : q ∈ Ici 0 ×ˢ univ) ↦ hq.1)
  have hΦ_cont : ContinuousOn Φ (Ici 0 ×ˢ univ) :=
    continuous_fst.continuousOn.prodMk
      ((hf_comp.mul (Real.continuous_cos.comp continuous_snd).continuousOn).prodMk
        (hf_comp.mul (Real.continuous_sin.comp continuous_snd).continuousOn))
  have hnull2 : (μx.prod μθ) (Iio 0 ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, withDensity_Iio_zero]; simp
  have hμ_null : (μx.prod μθ) (Ici 0 ×ˢ univ)ᶜ = 0 := by
    rwa [show (Ici 0 ×ˢ univ : Set (ℝ × ℝ))ᶜ = Iio 0 ×ˢ univ by ext ⟨x, θ⟩; simp [not_le]]
  have hΦ_aem : AEMeasurable Φ (μx.prod μθ) := by
    have h1 := hΦ_cont.aemeasurable (measurableSet_Ici.prod MeasurableSet.univ) (μ := μx.prod μθ)
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_null)] at h1
  rw [coneSurfaceMeasure3D_def, Measure.map_apply_of_aemeasurable hΦ_aem hK.measurableSet]
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  set R' : ℝ := max R 0
  have hsub : Φ ⁻¹' K ⊆ Icc 0 R' ×ˢ univ ∪ Iio 0 ×ˢ univ := by
    rintro ⟨x, θ⟩ hx
    rcases le_or_gt 0 x with hx0 | hx0
    · have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨Φ (x, θ), hx, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact Or.inl ⟨⟨hx0, (le_abs_self x).trans (hmem.trans (le_max_left R 0))⟩, mem_univ _⟩
    · exact Or.inr ⟨hx0, mem_univ _⟩
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [hnull2, add_zero, Measure.prod_prod]
  refine ENNReal.mul_lt_top ?_ (by simp [μθ, Real.volume_Ioc])
  rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr Icc_subset_Ici_self]
  exact setLIntegral_ofReal_lt_top_of_continuousOn isCompact_Icc measurableSet_Icc
    isCompact_Icc.measure_lt_top
    ((hf.continuousOn.mul (continuousOn_arc_factor hf)).mono Icc_subset_Ici_self)

end CurveAndCircularMeasures

end Papers.arxiv_2508_16909
end
