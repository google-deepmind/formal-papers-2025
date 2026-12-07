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

public import Papers.arxiv_2508_16909.PlanarRadon

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Axisymmetric Circular Regular-Singular Radon Measure Decomposition

Proves weak conservation-law identities (axial/mass/energy and radial momentum with hoop stress),
regular-singular Jordan/withDensity flux decompositions, and `circularLebesgue`-a.e. interior
Radon–Nikodym density formulas in meridional coordinates `(x, r)` for axisymmetric cone problems
under standard Lean axioms.

## Main declarations

* `integral_circularLebesgue_epigraph`, `integral_partialR_eq_partialY`,
  `circular_bdry_pair_integral`.
* `circular_weak_relaxation_axial`, `circular_weak_relaxation_radial`.
* `circular_flux_decomp`, `circular_rnDeriv_ae`, `circular_entropy_integral_zero`.

## Source correspondence

Corresponds to `arXiv:2508.16909v2` (`Main-v6.tex`):
- Section 4.3 (`Main-v6.tex:1239–1413`): `\label{eq436}`–`\label{solution u,v to Problem A'}`.
- Section 4.4 (`Main-v6.tex:1480–1541`): `\label{hsd axis ODE of weight functions 3D}`–
  `\label{a axis Radon measure solution  to B'}`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16909

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

/-- Integral against `circularLebesgue.restrict (epigraphDomain g)` equals
$\int_{\mathrm{epigraphDomain}\,g} r\,\Phi(x, r)\,\mathrm{d}x\,\mathrm{d}r$ when $g \ge 0$. -/
theorem integral_circularLebesgue_epigraph {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hgnn : ∀ x ≥ 0, 0 ≤ g x) (Φ : ℝ × ℝ → ℝ) :
    ∫ p, Φ p ∂circularLebesgue.restrict (epigraphDomain g) =
      ∫ p in epigraphDomain g, p.2 * Φ p := by
  have hΩ_m : MeasurableSet (epigraphDomain g) := measurableSet_epigraphDomain hg
  have hsub : epigraphDomain g ⊆ halfPlane :=
    fun p hp ↦ mem_halfPlane.mpr ((hgnn p.1 hp.1).trans hp.2.le)
  rw [circularLebesgue_def, restrict_withDensity hΩ_m, Measure.restrict_restrict hΩ_m,
    inter_eq_left.mpr hsub, integral_withDensity_eq_integral_toReal_smul
      continuous_snd.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hΩ_m fun p hp ↦ ?_
  simp [smul_eq_mul, ENNReal.toReal_ofReal ((hgnn p.1 hp.1).trans hp.2.le)]

/-- For any signed Radon measure vanishing outside `halfPlane`, integrating `partialR φ` agrees
with integrating `partialY φ` for every $C^1(\mathbb{R}^2)$ test function. -/
theorem integral_partialR_eq_partialY {m : LocallyFiniteSignedMeasure (ℝ × ℝ)}
    (hm : m.totalVariation halfPlaneᶜ = 0) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    m.integral (partialR φ) = m.integral (partialY φ) := by
  have hp0 : m.posPart halfPlaneᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_add_right le_rfl (s := halfPlaneᶜ)).trans_eq hm)
  have hn0 : m.negPart halfPlaneᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_add_left le_rfl (s := halfPlaneᶜ)).trans_eq hm)
  rw [LocallyFiniteSignedMeasure.integral_def, LocallyFiniteSignedMeasure.integral_def]
  congr 1
  · exact integral_congr_ae ((ae_iff.mpr hp0).mono fun p hp ↦
      partialR_eq_partialY_of_contDiff hφ (mem_halfPlane.mp hp))
  · exact integral_congr_ae ((ae_iff.mpr hn0).mono fun p hp ↦
      partialR_eq_partialY_of_contDiff hφ (mem_halfPlane.mp hp))

/-- `circularGraphArcMeasure g` vanishes outside `epigraphBoundary g`. -/
theorem circularGraphArcMeasure_compl_epigraphBoundary {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    circularGraphArcMeasure g (epigraphBoundary g)ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (graphArcMeasure_compl_epigraphBoundary hg)

/-- Almost every point with respect to `circularGraphArcMeasure g` lies on `epigraphBoundary g`. -/
theorem ae_mem_epigraphBoundary_circularGraphArcMeasure {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) :
    ∀ᵐ p ∂circularGraphArcMeasure g, p ∈ epigraphBoundary g :=
  ae_iff.mpr (circularGraphArcMeasure_compl_epigraphBoundary hg)

/-- `weightedCircularGraphDirac g w` has zero total variation outside `halfPlane` when $g \ge 0$. -/
theorem weightedCircularGraphDirac_compl_halfPlane {g w : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hgnn : ∀ x ≥ 0, 0 ≤ g x)
    (hw : LocallyIntegrableOn w (Ici 0) volume) :
    (weightedCircularGraphDirac g w hg hw).totalVariation halfPlaneᶜ = 0 := by
  have hsub : halfPlaneᶜ ⊆ (epigraphBoundary g)ᶜ :=
    compl_subset_compl.mpr fun p hp ↦ mem_halfPlane.mpr (hp.2.symm ▸ hgnn p.1 hp.1)
  have h0 : circularGraphArcMeasure g halfPlaneᶜ = 0 :=
    measure_mono_null hsub (circularGraphArcMeasure_compl_epigraphBoundary hg.continuousOn)
  rw [LocallyFiniteSignedMeasure.totalVariation_def, weightedCircularGraphDirac_def, add_apply,
    LocallyFiniteSignedMeasure.posPart_withDensity,
    LocallyFiniteSignedMeasure.negPart_withDensity,
    withDensity_absolutelyContinuous _ _ h0, withDensity_absolutelyContinuous _ _ h0, add_zero]

/-- `circularLebesgue.restrict s` vanishes outside `halfPlane`. -/
theorem circularLebesgue_restrict_compl_halfPlane (s : Set (ℝ × ℝ)) :
    (circularLebesgue.restrict s) halfPlaneᶜ = 0 := by
  have hm : MeasurableSet halfPlane := MeasurableSet.univ.prod measurableSet_Ici
  refine nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le s halfPlaneᶜ).trans_eq ?_)
  rw [circularLebesgue_def, withDensity_apply _ hm.compl, Measure.restrict_restrict hm.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- Integration-by-parts formula for a tangential pair of circular graph Dirac weights. -/
theorem circular_bdry_pair_integral {g w_a w_b W W' : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hgnn : ∀ x ≥ 0, 0 ≤ g x)
    (hwa : LocallyIntegrableOn w_a (Ici 0) volume)
    (hwb : LocallyIntegrableOn w_b (Ici 0) volume)
    (hrel : ∀ x ≥ 0, w_b x = derivWithin g (Ici 0) x * w_a x)
    (hW_eq : ∀ x ≥ 0, W x = g x * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) * w_a x)
    (hW0 : W 0 = 0) (hWc : ContinuousOn W (Ici 0)) (hW'c : ContinuousOn W' (Ici 0))
    (hWd : ∀ x > 0, HasDerivWithinAt W (W' x) (Ici 0) x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (weightedCircularGraphDirac g w_a hg hwa).integral (partialX φ) +
        (weightedCircularGraphDirac g w_b hg hwb).integral (partialR φ) =
      -∫ x in Ici (0 : ℝ), W' x * φ (x, g x) := by
  have hpX := continuous_partialX hφ
  have hpX_c := hasCompactSupport_partialX hφ hφc
  have hpY := continuous_partialY hφ
  have hpY_c := hasCompactSupport_partialY hφ hφc
  rw [integral_partialR_eq_partialY (weightedCircularGraphDirac_compl_halfPlane hg hgnn hwb) hφ,
    integral_weightedCircularGraphDirac hg hgnn hwa hpX hpX_c,
    integral_weightedCircularGraphDirac hg hgnn hwb hpY hpY_c]
  obtain ⟨R, hR, hRsupp⟩ := exists_support_radius hφc
  have hout : ∀ x ≥ R, (x, g x) ∉ tsupport φ := fun x hx ↦
    hRsupp _ (Or.inl (hx.trans (le_abs_self x)))
  have h1 : ∫ x in Ici (0 : ℝ), g x * w_a x * partialX φ (x, g x) *
        Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) =
      ∫ x in (0 : ℝ)..R, W x * partialX φ (x, g x) := by
    rw [setIntegral_congr_fun (g := fun x ↦ W x * partialX φ (x, g x)) measurableSet_Ici
      fun x hx ↦ by dsimp only; rw [hW_eq x hx]; ring]
    exact setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [partialX_eq_zero_of_notMem_tsupport (hout x hx), mul_zero]
  have h2 : ∫ x in Ici (0 : ℝ), g x * w_b x * partialY φ (x, g x) *
        Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) =
      ∫ x in (0 : ℝ)..R, W x * (derivWithin g (Ici 0) x * partialY φ (x, g x)) := by
    rw [setIntegral_congr_fun
      (g := fun x ↦ W x * (derivWithin g (Ici 0) x * partialY φ (x, g x))) measurableSet_Ici
      fun x hx ↦ by dsimp only; rw [hW_eq x hx, hrel x hx]; ring]
    exact setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      have hpY0 : partialY φ (x, g x) = 0 := by
        rw [← partialR_eq_partialY_of_contDiff hφ (p := (x, g x)) (hgnn x (hR.le.trans hx))]
        exact partialR_eq_zero_of_notMem_tsupport (hgnn x (hR.le.trans hx)) (hout x hx)
      rw [hpY0, mul_zero, mul_zero]
  have hgd_c : ContinuousOn (derivWithin g (Ici 0)) (Ici 0) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  set dφ : ℝ → ℝ := fun x ↦ partialX φ (x, g x) + derivWithin g (Ici 0) x * partialY φ (x, g x)
  have hdφ_c : ContinuousOn dφ (Ici 0) :=
    (hpX.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn) fun _ _ ↦ mem_univ _).add
      (hgd_c.mul (hpY.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn)
        fun _ _ ↦ mem_univ _))
  have hψ_c : ContinuousOn (fun x ↦ φ (x, g x)) (Ici 0) :=
    hφ.continuous.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn) fun _ _ ↦ mem_univ _
  have hi1 : IntervalIntegrable (fun x ↦ W x * partialX φ (x, g x)) volume 0 R :=
    ((hWc.mul (hpX.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn)
      fun _ _ ↦ mem_univ _)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hi2 : IntervalIntegrable (fun x ↦ W x * (derivWithin g (Ici 0) x * partialY φ (x, g x)))
      volume 0 R :=
    ((hWc.mul (hgd_c.mul (hpY.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn)
      fun _ _ ↦ mem_univ _))).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hsum : (∫ x in (0 : ℝ)..R, W x * partialX φ (x, g x)) +
        (∫ x in (0 : ℝ)..R, W x * (derivWithin g (Ici 0) x * partialY φ (x, g x))) =
      ∫ x in (0 : ℝ)..R, W x * dφ x := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [dφ]; ring
  have hftc : ∫ x in (0 : ℝ)..R, (W' x * φ (x, g x) + W x * dφ x) = 0 := by
    have hd : ∀ x ∈ Ioo 0 R, HasDerivWithinAt (fun t ↦ W t * φ (t, g t))
        (W' x * φ (x, g x) + W x * dφ x) (Ioi x) x := by
      intro x hx
      have hd_φ : HasDerivWithinAt (fun t ↦ φ (t, g t)) (dφ x) (Ici 0) x := by
        simpa [dφ, add_zero, partialR_eq_partialY_of_contDiff hφ (p := (x, g x))
          (hgnn x hx.1.le)] using
          hasDerivWithinAt_comp_shear hg hgnn hφ.contDiffOn hx.1.le le_rfl
      exact ((hWd x hx.1).mul hd_φ).mono (Ioi_subset_Ici_iff.mpr hx.1.le)
    have hint : IntervalIntegrable (fun x ↦ W' x * φ (x, g x) + W x * dφ x) volume 0 R :=
      (((hW'c.mul hψ_c).add (hWc.mul hdφ_c)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
        hR.le
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR.le
        ((hWc.mul hψ_c).mono Icc_subset_Ici_self) hd hint]
    simp [hW0, image_eq_zero_of_notMem_tsupport (hout R le_rfl)]
  have hiW' : IntervalIntegrable (fun x ↦ W' x * φ (x, g x)) volume 0 R :=
    ((hW'c.mul hψ_c).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hiWd : IntervalIntegrable (fun x ↦ W x * dφ x) volume 0 R :=
    ((hWc.mul hdφ_c).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  rw [intervalIntegral.integral_add hiW' hiWd] at hftc
  have hW'_cut : ∫ x in Ici (0 : ℝ), W' x * φ (x, g x) = ∫ x in (0 : ℝ)..R, W' x * φ (x, g x) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), mul_zero]
  linarith [h1, h2, hsum, hftc, hW'_cut]

/-- Axial/mass/energy weak conservation-law identity in meridional circular coordinates `(x, r)`. -/
theorem circular_weak_relaxation_axial {g w_a w_b w_src W : ℝ → ℝ} {c_x : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hg0 : g 0 = 0) (hgnn : ∀ x ≥ 0, 0 ≤ g x)
    (hwa : LocallyIntegrableOn w_a (Ici 0) volume)
    (hwb : LocallyIntegrableOn w_b (Ici 0) volume)
    (hw_src_c : ContinuousOn w_src (Ici 0))
    (hw_src : LocallyIntegrableOn w_src (Ici 0) volume)
    (hrel : ∀ x ≥ 0, w_b x = derivWithin g (Ici 0) x * w_a x)
    (hW_eq : ∀ x ≥ 0, W x = g x * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) * w_a x)
    (hW0 : W 0 = 0) (hWc : ContinuousOn W (Ici 0))
    (hode : ∀ x > 0, HasDerivWithinAt W
      (c_x * g x * derivWithin g (Ici 0) x +
        g x * w_src x * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)) (Ici 0) x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (c_x • LocallyFiniteSignedMeasure.ofMeasure (circularLebesgue.restrict (epigraphDomain g)) +
        weightedCircularGraphDirac g w_a hg hwa).integral (partialX φ) +
      (weightedCircularGraphDirac g w_b hg hwb).integral (partialR φ) +
      (weightedCircularGraphDirac g w_src hg hw_src).integral φ +
      ∫ r in Ici (0 : ℝ), r * c_x * φ (0, r) = 0 := by
  have hpX := continuous_partialX hφ
  have hpX_c := hasCompactSupport_partialX hφ hφc
  have hgd_c : ContinuousOn (derivWithin g (Ici 0)) (Ici 0) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  set W' : ℝ → ℝ := fun x ↦ c_x * g x * derivWithin g (Ici 0) x +
    g x * w_src x * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)
  have hW'c : ContinuousOn W' (Ici 0) :=
    ((continuousOn_const.mul hg.continuousOn).mul hgd_c).add
      ((hg.continuousOn.mul hw_src_c).mul (continuousOn_const.add (hgd_c.pow 2)).sqrt)
  rw [LocallyFiniteSignedMeasure.integral_add_measure
      (LocallyFiniteSignedMeasure.integrable_of_hasCompactSupport hpX hpX_c _)
      (LocallyFiniteSignedMeasure.integrable_of_hasCompactSupport hpX hpX_c _),
    LocallyFiniteSignedMeasure.integral_smul_measure,
    LocallyFiniteSignedMeasure.integral_ofMeasure,
    integral_circularLebesgue_epigraph hg.continuousOn hgnn,
    integral_epigraph_mul_partialX hg hg0 hgnn hφ hφc,
    add_assoc (c_x * _),
    circular_bdry_pair_integral hg hgnn hwa hwb hrel hW_eq hW0 hWc hW'c hode hφ hφc,
    integral_weightedCircularGraphDirac hg hgnn hw_src hφ.continuous hφc]
  obtain ⟨R, hR, hRsupp⟩ := exists_support_radius hφc
  have hout : ∀ x ≥ R, (x, g x) ∉ tsupport φ := fun x hx ↦
    hRsupp _ (Or.inl (hx.trans (le_abs_self x)))
  have hc1 : ∫ x in Ici (0 : ℝ), g x * derivWithin g (Ici 0) x * φ (x, g x) =
      ∫ x in (0 : ℝ)..R, g x * derivWithin g (Ici 0) x * φ (x, g x) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), mul_zero]
  have hc2 : ∫ x in Ici (0 : ℝ), W' x * φ (x, g x) = ∫ x in (0 : ℝ)..R, W' x * φ (x, g x) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), mul_zero]
  have hc3 : ∫ x in Ici (0 : ℝ),
        g x * w_src x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) =
      ∫ x in (0 : ℝ)..R,
        g x * w_src x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), mul_zero, zero_mul]
  have hrc : ∫ r in Ici (0 : ℝ), r * c_x * φ (0, r) = c_x * ∫ r in Ici (0 : ℝ), r * φ (0, r) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ici fun r _ ↦ by ring
  rw [hc1, hc2, hc3, hrc]
  have hψ_c : ContinuousOn (fun x ↦ φ (x, g x)) (Ici 0) :=
    hφ.continuous.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn) fun _ _ ↦ mem_univ _
  have hi_g : IntervalIntegrable (fun x ↦ g x * derivWithin g (Ici 0) x * φ (x, g x)) volume 0 R :=
    (((hg.continuousOn.mul hgd_c).mul hψ_c).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hR.le
  have hi_s : IntervalIntegrable
      (fun x ↦ g x * w_src x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))
      volume 0 R :=
    ((((hg.continuousOn.mul hw_src_c).mul hψ_c).mul
      (continuousOn_const.add (hgd_c.pow 2)).sqrt).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hW'_split : ∫ x in (0 : ℝ)..R, W' x * φ (x, g x) =
      (c_x * ∫ x in (0 : ℝ)..R, g x * derivWithin g (Ici 0) x * φ (x, g x)) +
        ∫ x in (0 : ℝ)..R,
          g x * w_src x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi_g.const_mul c_x) hi_s]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [W']; ring
  linarith [hW'_split]

/-- Radial momentum weak conservation-law identity in meridional circular coordinates `(x, r)`,
combining the radial pressure gradient against `circularLebesgue` with the hoop-stress source
against planar `volume`. -/
theorem circular_weak_relaxation_radial {g w_a w_b w_src W : ℝ → ℝ} {c_p : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hgnn : ∀ x ≥ 0, 0 ≤ g x) (hc_p : 0 ≤ c_p)
    (hwa : LocallyIntegrableOn w_a (Ici 0) volume)
    (hwb : LocallyIntegrableOn w_b (Ici 0) volume)
    (hw_src_c : ContinuousOn w_src (Ici 0))
    (hw_src : LocallyIntegrableOn w_src (Ici 0) volume)
    (hrel : ∀ x ≥ 0, w_b x = derivWithin g (Ici 0) x * w_a x)
    (hW_eq : ∀ x ≥ 0, W x = g x * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) * w_a x)
    (hW0 : W 0 = 0) (hWc : ContinuousOn W (Ici 0))
    (hode : ∀ x > 0, HasDerivWithinAt W
      (-c_p * g x + g x * w_src x * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)) (Ici 0) x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    let Ω := epigraphDomain g
    let _ := IsFiniteMeasureOnCompacts.smul (circularLebesgue.restrict Ω)
      (c := ENNReal.ofReal c_p) ENNReal.ofReal_ne_top
    let _ := IsFiniteMeasureOnCompacts.smul (volume.restrict Ω)
      (c := ENNReal.ofReal c_p) ENNReal.ofReal_ne_top
    (weightedCircularGraphDirac g w_a hg hwa).integral (partialX φ) +
      (weightedCircularGraphDirac g w_b hg hwb +
        LocallyFiniteSignedMeasure.ofMeasure
          (ENNReal.ofReal c_p • circularLebesgue.restrict Ω)).integral (partialR φ) +
      (LocallyFiniteSignedMeasure.ofMeasure (ENNReal.ofReal c_p • volume.restrict Ω)).integral φ +
      (weightedCircularGraphDirac g w_src hg hw_src).integral φ = 0 := by
  intro Ω _ _
  have _ := IsFiniteMeasureOnCompacts.smul (circularLebesgue.restrict Ω)
    (c := ENNReal.ofReal c_p) ENNReal.ofReal_ne_top
  have _ := IsFiniteMeasureOnCompacts.smul (volume.restrict Ω)
    (c := ENNReal.ofReal c_p) ENNReal.ofReal_ne_top
  have hpY := continuous_partialY hφ
  have hpY_c := hasCompactSupport_partialY hφ hφc
  set m₁ := weightedCircularGraphDirac g w_b hg hwb
  set m₂ := LocallyFiniteSignedMeasure.ofMeasure
    (ENNReal.ofReal c_p • circularLebesgue.restrict Ω)
  have hsum_compl : (m₁ + m₂).totalVariation halfPlaneᶜ = 0 := by
    have hac₁ : m₁.AbsolutelyContinuous (m₁.totalVariation + m₂.totalVariation) :=
      (LocallyFiniteSignedMeasure.absolutelyContinuous_iff_totalVariation _ _).mpr
        (Measure.le_add_right le_rfl).absolutelyContinuous
    have hac₂ : m₂.AbsolutelyContinuous (m₁.totalVariation + m₂.totalVariation) :=
      (LocallyFiniteSignedMeasure.absolutelyContinuous_iff_totalVariation _ _).mpr
        (Measure.le_add_left le_rfl).absolutelyContinuous
    refine (LocallyFiniteSignedMeasure.absolutelyContinuous_iff_totalVariation _ _).mp
      (hac₁.add hac₂) ?_
    rw [add_apply, weightedCircularGraphDirac_compl_halfPlane hg hgnn hwb, zero_add,
      LocallyFiniteSignedMeasure.totalVariation_ofMeasure, smul_apply,
      circularLebesgue_restrict_compl_halfPlane, smul_zero]
  have hgd_c : ContinuousOn (derivWithin g (Ici 0)) (Ici 0) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  set W' : ℝ → ℝ := fun x ↦ -c_p * g x +
    g x * w_src x * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)
  have hW'c : ContinuousOn W' (Ici 0) :=
    (continuousOn_const.mul hg.continuousOn).add
      ((hg.continuousOn.mul hw_src_c).mul (continuousOn_const.add (hgd_c.pow 2)).sqrt)
  have hbdry := circular_bdry_pair_integral hg hgnn hwa hwb hrel hW_eq hW0 hWc hW'c hode hφ hφc
  rw [integral_partialR_eq_partialY (weightedCircularGraphDirac_compl_halfPlane hg hgnn hwb) hφ]
    at hbdry
  rw [integral_partialR_eq_partialY hsum_compl hφ,
    LocallyFiniteSignedMeasure.integral_add_measure
      (LocallyFiniteSignedMeasure.integrable_of_hasCompactSupport hpY hpY_c _)
      (LocallyFiniteSignedMeasure.integrable_of_hasCompactSupport hpY hpY_c _),
    ← add_assoc ((weightedCircularGraphDirac g w_a hg hwa).integral (partialX φ)),
    hbdry, show m₂ = LocallyFiniteSignedMeasure.ofMeasure
      (ENNReal.ofReal c_p • circularLebesgue.restrict Ω) from rfl,
    ofMeasure_smul_eq hc_p, ofMeasure_smul_eq hc_p,
    LocallyFiniteSignedMeasure.integral_smul_measure,
    LocallyFiniteSignedMeasure.integral_smul_measure,
    LocallyFiniteSignedMeasure.integral_ofMeasure,
    LocallyFiniteSignedMeasure.integral_ofMeasure,
    integral_circularLebesgue_epigraph hg.continuousOn hgnn,
    integral_weightedCircularGraphDirac hg hgnn hw_src hφ.continuous hφc]
  have hΩ_m : MeasurableSet Ω := measurableSet_epigraphDomain hg.continuousOn
  have hpY_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 * partialY φ p) Ω volume := by
    have hK : IsCompact (tsupport φ ∩ closure Ω) := hφc.inter_right isClosed_closure
    have hind : (tsupport φ ∩ Ω).indicator (fun p : ℝ × ℝ ↦ p.2 * partialY φ p) =
        Ω.indicator (fun p : ℝ × ℝ ↦ p.2 * partialY φ p) := by
      ext p
      by_cases hp : p ∈ Ω
      · by_cases hts : p ∈ tsupport φ
        · simp [hp, hts]
        · have hpY0 : partialY φ p = 0 := by
            rw [← partialR_eq_partialY_of_contDiff hφ ((hgnn p.1 hp.1).trans hp.2.le)]
            exact partialR_eq_zero_of_notMem_tsupport ((hgnn p.1 hp.1).trans hp.2.le) hts
          simp [hp, hts, hpY0]
      · simp [hp]
    rw [← integrable_indicator_iff hΩ_m, ← hind]
    exact (integrable_indicator_iff ((isClosed_tsupport φ).measurableSet.inter hΩ_m)).mpr
      (((continuous_snd.mul hpY).continuousOn.integrableOn_compact hK).mono_set
        (inter_subset_inter_right _ subset_closure))
  have hφ_int : IntegrableOn φ Ω volume := hφ.continuous.integrable_of_hasCompactSupport hφc
    |>.integrableOn
  have hcomb_Ω : (∫ p in Ω, p.2 * partialY φ p) + (∫ p in Ω, φ p) =
      -∫ x in Ici (0 : ℝ), g x * φ (x, g x) := by
    rw [← integral_add hpY_int hφ_int,
      setIntegral_congr_fun (g := fun p ↦ p.2 * partialR φ p + φ p) hΩ_m fun p hp ↦ by
        dsimp only
        rw [partialR_eq_partialY_of_contDiff hφ ((hgnn p.1 hp.1).trans hp.2.le)],
      integral_epigraph_mul_partialR_add hg hgnn hφ hφc]
  obtain ⟨R, hR, hRsupp⟩ := exists_support_radius hφc
  have hout : ∀ x ≥ R, (x, g x) ∉ tsupport φ := fun x hx ↦
    hRsupp _ (Or.inl (hx.trans (le_abs_self x)))
  have hc1 : ∫ x in Ici (0 : ℝ), g x * φ (x, g x) = ∫ x in (0 : ℝ)..R, g x * φ (x, g x) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), mul_zero]
  have hc2 : ∫ x in Ici (0 : ℝ), W' x * φ (x, g x) = ∫ x in (0 : ℝ)..R, W' x * φ (x, g x) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), mul_zero]
  have hc3 : ∫ x in Ici (0 : ℝ),
        g x * w_src x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) =
      ∫ x in (0 : ℝ)..R,
        g x * w_src x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), mul_zero, zero_mul]
  have hψ_c : ContinuousOn (fun x ↦ φ (x, g x)) (Ici 0) :=
    hφ.continuous.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn) fun _ _ ↦ mem_univ _
  have hi_g : IntervalIntegrable (fun x ↦ g x * φ (x, g x)) volume 0 R :=
    ((hg.continuousOn.mul hψ_c).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hi_s : IntervalIntegrable
      (fun x ↦ g x * w_src x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))
      volume 0 R :=
    ((((hg.continuousOn.mul hw_src_c).mul hψ_c).mul
      (continuousOn_const.add (hgd_c.pow 2)).sqrt).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hW'_split : ∫ x in (0 : ℝ)..R, W' x * φ (x, g x) =
      (-c_p * ∫ x in (0 : ℝ)..R, g x * φ (x, g x)) +
        ∫ x in (0 : ℝ)..R,
          g x * w_src x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi_g.const_mul (-c_p)) hi_s]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [W']; ring
  have hlin : c_p * (∫ p in Ω, p.2 * partialY φ p) + c_p * (∫ p in Ω, φ p) =
      -c_p * ∫ x in (0 : ℝ)..R, g x * φ (x, g x) := by
    calc c_p * (∫ p in Ω, p.2 * partialY φ p) + c_p * (∫ p in Ω, φ p)
        = c_p * ((∫ p in Ω, p.2 * partialY φ p) + (∫ p in Ω, φ p)) := by ring
      _ = c_p * (-∫ x in Ici (0 : ℝ), g x * φ (x, g x)) := by rw [hcomb_Ω]
      _ = -c_p * ∫ x in (0 : ℝ)..R, g x * φ (x, g x) := by rw [hc1]; ring
  rw [hc2, hc3]
  linarith [hlin, hW'_split]

/-- Regular-singular Radon–Nikodym flux decomposition in meridional circular coordinates `(x, r)`
for a uniform bulk density on `circularLebesgue.restrict (epigraphDomain g)` plus a weighted
circular graph Dirac concentration layer. -/
theorem circular_flux_decomp {g w_ρ w f_Γ : ℝ → ℝ} {c_ρ c_f : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hc_ρ : 0 < c_ρ)
    (hw_ρ_li : LocallyIntegrableOn w_ρ (Ici 0) volume) (hw_ρ0 : ∀ x ≥ 0, 0 ≤ w_ρ x)
    (hf_Γ_c : ContinuousOn f_Γ (Ici 0)) (hw_li : LocallyIntegrableOn w (Ici 0) volume)
    (hw_eq : ∀ x ≥ 0, w x = w_ρ x * f_Γ x) :
    let Ω := epigraphDomain g
    let Γ := epigraphBoundary g
    let varrho := ENNReal.ofReal c_ρ • circularLebesgue.restrict Ω + nonnegCircularGraphDirac g w_ρ
    let m := (c_ρ * c_f) • LocallyFiniteSignedMeasure.ofMeasure (circularLebesgue.restrict Ω) +
      weightedCircularGraphDirac g w hg hw_li
    let f : ℝ × ℝ → ℝ := fun p ↦ Ω.indicator (fun _ ↦ c_f) p + Γ.indicator (fun q ↦ f_Γ q.1) p
    m.AbsolutelyContinuous varrho ∧
      m.totalVariation (closure Ω)ᶜ = 0 ∧
      f =ᵐ[varrho] m.rnDeriv varrho := by
  intro Ω Γ varrho m f
  have hΩ_m : MeasurableSet Ω := measurableSet_epigraphDomain hg.continuousOn
  have hΓ_m : MeasurableSet Γ := measurableSet_epigraphBoundary hg.continuousOn
  have hdisj : Disjoint Ω Γ := disjoint_epigraphDomain_epigraphBoundary g
  have hf_Ω : ∀ p ∈ Ω, f p = c_f := fun p hp ↦ by
    simp [f, indicator_of_mem hp, indicator_of_notMem (disjoint_left.mp hdisj hp)]
  have hf_Γ : ∀ p ∈ Γ, f p = f_Γ p.1 := fun p hp ↦ by
    simp [f, indicator_of_notMem (disjoint_right.mp hdisj hp), indicator_of_mem hp]
  set μ₁ : Measure (ℝ × ℝ) := ENNReal.ofReal c_ρ • circularLebesgue.restrict Ω
  set μ₂ : Measure (ℝ × ℝ) := nonnegCircularGraphDirac g w_ρ
  have _ : IsFiniteMeasureOnCompacts μ₁ :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have _ : IsFiniteMeasureOnCompacts μ₂ :=
    isFiniteMeasureOnCompacts_nonnegCircularGraphDirac hg hw_ρ_li
  have _ : IsFiniteMeasureOnCompacts varrho :=
    ⟨fun _ hK ↦ by
      rw [show varrho = μ₁ + μ₂ from rfl, add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hμ₁_compl : μ₁ Ωᶜ = 0 := by
    rw [show μ₁ = ENNReal.ofReal c_ρ • circularLebesgue.restrict Ω from rfl, smul_apply,
      Measure.restrict_apply hΩ_m.compl, compl_inter_self, measure_empty, smul_zero]
  have hμ₂_compl : μ₂ Γᶜ = 0 :=
    withDensity_absolutelyContinuous _ _
      (circularGraphArcMeasure_compl_epigraphBoundary hg.continuousOn)
  have hf_li : LocallyIntegrable f varrho := by
    rw [locallyIntegrable_iff]; intro K hK
    refine IntegrableOn.add ?_ ?_
    · exact (continuousOn_const.integrableOn_compact hK).indicator hΩ_m
    · rw [IntegrableOn, integrable_indicator_iff hΓ_m, IntegrableOn,
        Measure.restrict_restrict hΓ_m]
      have hΓK : IsCompact (Γ ∩ K) := hK.inter_left (isClosed_epigraphBoundary hg.continuousOn)
      exact (hf_Γ_c.comp continuousOn_fst fun q (hq : q ∈ Γ ∩ K) ↦ hq.1.1).integrableOn_compact hΓK
  have hm_eq : m = LocallyFiniteSignedMeasure.withDensity varrho f hf_li := by
    set m₁ := (c_ρ * c_f) • LocallyFiniteSignedMeasure.ofMeasure (circularLebesgue.restrict Ω)
    set m₂ := weightedCircularGraphDirac g w hg hw_li
    have hm₁_Γ : m₁.posPart Γ = 0 ∧ m₁.negPart Γ = 0 := by
      have hΩΓ : (circularLebesgue.restrict Ω) Γ = 0 := by
        rw [Measure.restrict_apply hΓ_m, hdisj.symm.inter_eq, measure_empty]
      rcases le_total 0 (c_ρ * c_f) with hc | hc
      · simp [m₁, LocallyFiniteSignedMeasure.posPart_smul_of_nonneg hc,
          LocallyFiniteSignedMeasure.negPart_smul_of_nonneg hc, hΩΓ]
      · simp [m₁, LocallyFiniteSignedMeasure.posPart_smul_of_nonpos hc,
          LocallyFiniteSignedMeasure.negPart_smul_of_nonpos hc, hΩΓ]
    have hm₂_Γc : m₂.posPart Γᶜ = 0 ∧ m₂.negPart Γᶜ = 0 :=
      ⟨withDensity_absolutelyContinuous _ _
        (circularGraphArcMeasure_compl_epigraphBoundary hg.continuousOn),
        withDensity_absolutelyContinuous _ _
          (circularGraphArcMeasure_compl_epigraphBoundary hg.continuousOn)⟩
    have hms₁₂ : m₁.posPart ⟂ₘ m₂.negPart := ⟨Γ, hΓ_m, hm₁_Γ.1, hm₂_Γc.2⟩
    have hms₂₁ : m₂.posPart ⟂ₘ m₁.negPart := ⟨Γᶜ, hΓ_m.compl, hm₂_Γc.1, by simpa using hm₁_Γ.2⟩
    have hw_ρ_aem : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (w_ρ p.1))
        (circularGraphArcMeasure g) :=
      (locallyIntegrable_fst_circularGraphArcMeasure hg hw_ρ_li).aestronglyMeasurable.aemeasurable
        |>.ennreal_ofReal
    have hf_Γ_aem : AEMeasurable (fun p : ℝ × ℝ ↦ f_Γ p.1) (circularGraphArcMeasure g) :=
      (locallyIntegrable_fst_circularGraphArcMeasure hg
        (hf_Γ_c.locallyIntegrableOn measurableSet_Ici)).aestronglyMeasurable.aemeasurable
    have hmem_ae := ae_mem_epigraphBoundary_circularGraphArcMeasure hg.continuousOn
    have hf_aem : AEMeasurable f (circularGraphArcMeasure g) :=
      hf_Γ_aem.congr (hmem_ae.mono fun p hp ↦ (hf_Γ p hp).symm)
    have hμ₁_wd (sgn : ℝ) : μ₁.withDensity (fun p ↦ ENNReal.ofReal (sgn * f p)) =
        ENNReal.ofReal (c_ρ * (sgn * c_f)) • circularLebesgue.restrict Ω := by
      rw [show μ₁ = ENNReal.ofReal c_ρ • circularLebesgue.restrict Ω from rfl,
        withDensity_smul_measure]
      have hae : (fun p ↦ ENNReal.ofReal (sgn * f p)) =ᵐ[circularLebesgue.restrict Ω]
          fun _ ↦ ENNReal.ofReal (sgn * c_f) :=
        (ae_restrict_mem hΩ_m).mono fun p hp ↦ by dsimp only; rw [hf_Ω p hp]
      rw [withDensity_congr_ae hae, withDensity_const, smul_smul,
        ← ENNReal.ofReal_mul hc_ρ.le]
    have hμ₂_wd (sgn : ℝ) : μ₂.withDensity (fun p ↦ ENNReal.ofReal (sgn * f p)) =
        (circularGraphArcMeasure g).withDensity (fun p ↦ ENNReal.ofReal (sgn * w p.1)) := by
      rw [show μ₂ = nonnegCircularGraphDirac g w_ρ from rfl, nonnegCircularGraphDirac_def,
        ← withDensity_mul₀ hw_ρ_aem (hf_aem.const_mul sgn).ennreal_ofReal]
      refine withDensity_congr_ae (hmem_ae.mono fun p hp ↦ ?_)
      simp only [Pi.mul_apply, hf_Γ p hp, ← ENNReal.ofReal_mul (hw_ρ0 p.1 hp.1), hw_eq p.1 hp.1]
      ring_nf
    refine LocallyFiniteSignedMeasure.ext ?_ ?_
    · rw [show m = m₁ + m₂ from rfl,
        LocallyFiniteSignedMeasure.posPart_add_eq_of_mutuallySingular hms₁₂ hms₂₁,
        LocallyFiniteSignedMeasure.posPart_withDensity,
        show varrho = μ₁ + μ₂ from rfl, withDensity_add_measure]
      have h1 := hμ₁_wd 1; simp only [one_mul] at h1
      have h2 := hμ₂_wd 1; simp only [one_mul] at h2
      rw [h1, h2, show m₂.posPart =
        (circularGraphArcMeasure g).withDensity (fun p ↦ ENNReal.ofReal (w p.1)) from rfl]
      congr 1
      rcases le_total 0 (c_ρ * c_f) with hc | hc
      · simp [m₁, LocallyFiniteSignedMeasure.posPart_smul_of_nonneg hc]
      · rw [show m₁ = (c_ρ * c_f) • LocallyFiniteSignedMeasure.ofMeasure
              (circularLebesgue.restrict Ω) from rfl,
          LocallyFiniteSignedMeasure.posPart_smul_of_nonpos hc,
          LocallyFiniteSignedMeasure.negPart_ofMeasure, smul_zero,
          ENNReal.ofReal_eq_zero.mpr hc, zero_smul]
    · rw [show m = m₁ + m₂ from rfl,
        LocallyFiniteSignedMeasure.negPart_add_eq_of_mutuallySingular hms₁₂ hms₂₁,
        LocallyFiniteSignedMeasure.negPart_withDensity,
        show varrho = μ₁ + μ₂ from rfl, withDensity_add_measure]
      have h1 := hμ₁_wd (-1); simp only [neg_one_mul, mul_neg] at h1
      have h2 := hμ₂_wd (-1); simp only [neg_one_mul] at h2
      rw [h1, h2, show m₂.negPart =
        (circularGraphArcMeasure g).withDensity (fun p ↦ ENNReal.ofReal (-w p.1)) from rfl]
      congr 1
      rcases le_total 0 (c_ρ * c_f) with hc | hc
      · rw [show m₁ = (c_ρ * c_f) • LocallyFiniteSignedMeasure.ofMeasure
              (circularLebesgue.restrict Ω) from rfl,
          LocallyFiniteSignedMeasure.negPart_smul_of_nonneg hc,
          LocallyFiniteSignedMeasure.negPart_ofMeasure, smul_zero,
          ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hc), zero_smul]
      · simp [m₁, LocallyFiniteSignedMeasure.negPart_smul_of_nonpos hc]
  have hac : m.AbsolutelyContinuous varrho :=
    hm_eq ▸ LocallyFiniteSignedMeasure.absolutelyContinuous_withDensity varrho f hf_li
  have hvarrho_compl : varrho (closure Ω)ᶜ = 0 := by
    rw [closure_epigraphDomain hg.continuousOn, ← epigraphDomain_union_epigraphBoundary,
      compl_union]
    have h1 : μ₁ (Ωᶜ ∩ Γᶜ) = 0 := measure_mono_null inter_subset_left hμ₁_compl
    have h2 : μ₂ (Ωᶜ ∩ Γᶜ) = 0 := measure_mono_null inter_subset_right hμ₂_compl
    rw [show varrho = μ₁ + μ₂ from rfl, add_apply, h1, h2, add_zero]
  have htv_compl : m.totalVariation (closure Ω)ᶜ = 0 :=
    (LocallyFiniteSignedMeasure.absolutelyContinuous_iff_totalVariation m varrho).mp hac
      hvarrho_compl
  have hrn : f =ᵐ[varrho] m.rnDeriv varrho :=
    (hm_eq ▸ LocallyFiniteSignedMeasure.rnDeriv_withDensity varrho hf_li).symm
  exact ⟨hac, htv_compl, hrn⟩

/-- `circularLebesgue`-a.e. Radon–Nikodym densities for a uniform circular bulk measure plus a
singular circular boundary Dirac measure, together with the planar hoop-stress density. -/
theorem circular_rnDeriv_ae {g w_ρ : ℝ → ℝ} {c_ρ c_p : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hw_ρ : LocallyIntegrableOn w_ρ (Ici 0) volume)
    (hc_ρ : 0 ≤ c_ρ) (hc_p : 0 ≤ c_p) :
    let Ω := epigraphDomain g
    let varrho := ENNReal.ofReal c_ρ • circularLebesgue.restrict Ω + nonnegCircularGraphDirac g w_ρ
    let wp_meas := ENNReal.ofReal c_p • circularLebesgue.restrict Ω
    let wp_prime := ENNReal.ofReal c_p • volume.restrict Ω
    ∀ᵐ p ∂circularLebesgue, p ∉ epigraphBoundary g ∧
      (varrho.rnDeriv circularLebesgue p).toReal = Ω.indicator (fun _ ↦ c_ρ) p ∧
      (wp_meas.rnDeriv circularLebesgue p).toReal = Ω.indicator (fun _ ↦ c_p) p ∧
      (wp_prime.rnDeriv volume p).toReal = Ω.indicator (fun _ ↦ c_p) p := by
  intro Ω varrho wp_meas wp_prime
  have hΩ_m : MeasurableSet Ω := measurableSet_epigraphDomain hg.continuousOn
  have hΓ_m : MeasurableSet (epigraphBoundary g) := measurableSet_epigraphBoundary hg.continuousOn
  have hΓ_zero : circularLebesgue (epigraphBoundary g) = 0 :=
    circularLebesgue_epigraphBoundary_eq_zero hg.continuousOn
  have _ : IsFiniteMeasureOnCompacts (nonnegCircularGraphDirac g w_ρ) :=
    isFiniteMeasureOnCompacts_nonnegCircularGraphDirac hg hw_ρ
  have hsing : nonnegCircularGraphDirac g w_ρ ⟂ₘ circularLebesgue :=
    ⟨(epigraphBoundary g)ᶜ, hΓ_m.compl,
      withDensity_absolutelyContinuous _ _
        (circularGraphArcMeasure_compl_epigraphBoundary hg.continuousOn),
      by simpa using hΓ_zero⟩
  have hsmul_wd (c : ℝ) : ENNReal.ofReal c • circularLebesgue.restrict Ω =
      circularLebesgue.withDensity (Ω.indicator fun _ ↦ ENNReal.ofReal c) := by
    ext s hs
    rw [withDensity_apply _ hs, setLIntegral_indicator hΩ_m, setLIntegral_const,
      smul_apply, Measure.restrict_apply hs, smul_eq_mul, inter_comm]
  have hrn_smul (c : ℝ) :
      (ENNReal.ofReal c • circularLebesgue.restrict Ω).rnDeriv circularLebesgue
        =ᵐ[circularLebesgue] Ω.indicator fun _ ↦ ENNReal.ofReal c := by
    rw [hsmul_wd c]
    exact Measure.rnDeriv_withDensity circularLebesgue (measurable_const.indicator hΩ_m)
  have _ : IsFiniteMeasureOnCompacts (ENNReal.ofReal c_ρ • circularLebesgue.restrict Ω) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have hrn_sing : (nonnegCircularGraphDirac g w_ρ).rnDeriv circularLebesgue
      =ᵐ[circularLebesgue] 0 :=
    (Measure.rnDeriv_eq_zero _ _).mpr hsing
  have hrn_add := Measure.rnDeriv_add' (ENNReal.ofReal c_ρ • circularLebesgue.restrict Ω)
    (nonnegCircularGraphDirac g w_ρ) circularLebesgue
  have hae_Γ : ∀ᵐ p ∂circularLebesgue, p ∉ epigraphBoundary g := by
    rw [ae_iff]; convert hΓ_zero using 2; ext p; exact Classical.not_not
  have hac_vol : circularLebesgue ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hae_prime : ∀ᵐ p ∂circularLebesgue,
      (wp_prime.rnDeriv volume p).toReal = Ω.indicator (fun _ ↦ c_p) p :=
    hac_vol.ae_le ((epigraph_rnDeriv_volume_ae hg hw_ρ hc_ρ hc_p).mono fun _ h ↦ h.2.2)
  filter_upwards [hae_Γ, hrn_add, hrn_smul c_ρ, hrn_smul c_p, hrn_sing, hae_prime] with
    p hpΓ hadd hρ hp h0 hpr
  refine ⟨hpΓ, ?_, ?_, hpr⟩
  · change ((ENNReal.ofReal c_ρ • circularLebesgue.restrict Ω +
        nonnegCircularGraphDirac g w_ρ).rnDeriv circularLebesgue p).toReal = _
    rw [hadd, Pi.add_apply, hρ, h0, Pi.zero_apply, add_zero]
    by_cases hpΩ : p ∈ Ω <;> simp [hpΩ, ENNReal.toReal_ofReal hc_ρ]
  · change ((ENNReal.ofReal c_p • circularLebesgue.restrict Ω).rnDeriv circularLebesgue
        p).toReal = _
    rw [hp]
    by_cases hpΩ : p ∈ Ω <;> simp [hpΩ, ENNReal.toReal_ofReal hc_p]

/-- Vanishing of the weak axisymmetric polytropic entropy integral on any open bulk subset
`U ⊆ epigraphDomain g`, for any $C^1$ compactly supported test function supported in `U`. -/
theorem circular_entropy_integral_zero {g w_ρ : ℝ → ℝ} {c_ρ c_p c_v γ : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hg0 : g 0 = 0) (hgnn : ∀ x ≥ 0, 0 ≤ g x)
    (hw_ρ : LocallyIntegrableOn w_ρ (Ici 0) volume) (hc_ρ : 0 ≤ c_ρ) (hc_p : 0 ≤ c_p)
    {u v : ℝ × ℝ → ℝ} (hu : ∀ p ∈ epigraphDomain g, u p = c_v)
    (hv : ∀ p ∈ epigraphDomain g, v p = 0)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ epigraphDomain g)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ p in U, ((ENNReal.ofReal c_ρ • circularLebesgue.restrict (epigraphDomain g) +
          nonnegCircularGraphDirac g w_ρ).rnDeriv circularLebesgue p).toReal *
        Real.log (((ENNReal.ofReal c_p • circularLebesgue.restrict (epigraphDomain g)).rnDeriv
          circularLebesgue p).toReal /
          ((ENNReal.ofReal c_ρ • circularLebesgue.restrict (epigraphDomain g) +
            nonnegCircularGraphDirac g w_ρ).rnDeriv circularLebesgue p).toReal ^ γ) *
        (u p * partialX φ p + v p * partialR φ p) ∂circularLebesgue = 0 := by
  let Ω := epigraphDomain g
  let varrho := ENNReal.ofReal c_ρ • circularLebesgue.restrict Ω + nonnegCircularGraphDirac g w_ρ
  let wp_meas := ENNReal.ofReal c_p • circularLebesgue.restrict Ω
  have hφ_g (x : ℝ) : φ (x, g x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    exact absurd (hU_sub (hφU h)).2 (lt_irrefl (g x))
  have hφ_0 (r : ℝ) : φ (0, r) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hU_open (0, r) (hφU h)
    have hmem : (-ε / 2, r) ∈ U := hεsub <| by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hdiv : |-ε / 2 - 0| = ε / 2 := by
        rw [sub_zero, show (-ε / 2 : ℝ) = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      rw [hdiv, max_eq_left (half_pos hε).le]
      exact half_lt_self hε
    linarith [(hU_sub hmem).1]
  let C : ℝ := c_ρ * Real.log (c_p / c_ρ ^ γ) * c_v
  have hae_eq : (fun p ↦ (varrho.rnDeriv circularLebesgue p).toReal *
        Real.log ((wp_meas.rnDeriv circularLebesgue p).toReal /
          (varrho.rnDeriv circularLebesgue p).toReal ^ γ) *
        (u p * partialX φ p + v p * partialR φ p)) =ᵐ[circularLebesgue.restrict U]
      fun p ↦ C * partialX φ p := by
    filter_upwards [ae_restrict_mem hU_open.measurableSet,
      ae_restrict_of_ae (circular_rnDeriv_ae hg hw_ρ hc_ρ hc_p)] with p hpU hp
    have hpΩ : p ∈ Ω := hU_sub hpU
    rw [hp.2.1, hp.2.2.1, indicator_of_mem hpΩ, indicator_of_mem hpΩ, hu p hpΩ, hv p hpΩ]
    dsimp only [C]
    ring
  rw [integral_congr_ae hae_eq, integral_const_mul]
  have hind_eq : U.indicator (partialX φ) = Ω.indicator (partialX φ) := by
    ext p
    by_cases hpU : p ∈ U
    · rw [indicator_of_mem hpU, indicator_of_mem (hU_sub hpU)]
    · have hpX0 : partialX φ p = 0 := partialX_eq_zero_of_notMem_tsupport fun h ↦ hpU (hφU h)
      by_cases hpΩ : p ∈ Ω
      · simp [hpU, hpΩ, hpX0]
      · simp [hpU, hpΩ]
  rw [← integral_indicator hU_open.measurableSet, hind_eq,
    integral_indicator (measurableSet_epigraphDomain hg.continuousOn)]
  change C * ∫ p, partialX φ p ∂(circularLebesgue.restrict Ω) = 0
  rw [integral_circularLebesgue_epigraph hg.continuousOn hgnn,
    integral_epigraph_mul_partialX hg hg0 hgnn hφ hφc]
  have hi1 : ∫ x in Ici (0 : ℝ), g x * derivWithin g (Ici 0) x * φ (x, g x) = 0 := by
    simp [hφ_g]
  have hi2 : ∫ r in Ici (0 : ℝ), r * φ (0, r) = 0 := by
    simp [hφ_0]
  rw [hi1, hi2, sub_zero, mul_zero]

end Papers.arxiv_2508_16909
end
