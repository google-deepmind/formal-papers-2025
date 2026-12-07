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

public import Papers.arxiv_2508_16909.EpigraphCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Regular-Singular Radon Measure Decomposition

Proves weak conservation-law identities, regular-singular Jordan/withDensity flux decompositions,
and Lebesgue-a.e. Radon–Nikodym interior density formulas for uniform planar epigraph bulk measures
paired with weighted graph Dirac boundary concentration layers under standard Lean axioms.

## Main declarations

* `ofMeasure_smul_eq`: nonnegative scalar commutation with `LocallyFiniteSignedMeasure.ofMeasure`.
* `epigraph_weak_relaxation`: weak conservation-law identity for uniform bulk flux plus a $C^1$
  boundary concentration weight.
* `epigraph_flux_decomp`: regular-singular Radon–Nikodym decomposition
  `f =ᵐ[varrho] m.rnDeriv varrho`.
* `epigraph_rnDeriv_volume_ae`: Lebesgue-a.e. interior Radon–Nikodym densities.
* `epigraph_entropy_integral_zero`: vanishing of the weak polytropic entropy integral on open
  positive-density bulk subsets.

## Source correspondence

Corresponds to `arXiv:2508.16909v2` (`Main-v6.tex`):
- Section 3.1 (`Main-v6.tex:509–652`): `\label{2.10}`–`\label{2.25}`.
- Section 3.2 (`Main-v6.tex:736–811`): `\label{3.10}`–`\label{2.47}`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16909

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

/-- Nonnegative scalar multiples of an embedded locally finite measure commute with `ofMeasure`. -/
theorem ofMeasure_smul_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasureOnCompacts μ]
    {c : ℝ} (hc : 0 ≤ c) :
    have _ := IsFiniteMeasureOnCompacts.smul μ (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
    LocallyFiniteSignedMeasure.ofMeasure (ENNReal.ofReal c • μ) =
      c • LocallyFiniteSignedMeasure.ofMeasure μ := by
  have _ := IsFiniteMeasureOnCompacts.smul μ (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  exact LocallyFiniteSignedMeasure.ext
    (by simp [LocallyFiniteSignedMeasure.posPart_smul_of_nonneg hc])
    (by simp [LocallyFiniteSignedMeasure.negPart_smul_of_nonneg hc])

/-- Weak conservation-law identity on `epigraphDomain g` for a uniform bulk flux plus a continuous
boundary concentration weight satisfying the tangential flux relation and boundary ODE. -/
theorem epigraph_weak_relaxation {g w_m w_n w_b : ℝ → ℝ} {c_x c_y : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hg0 : g 0 = 0) (hgnn : ∀ x ≥ 0, 0 ≤ g x)
    (hwm_c : ContinuousOn w_m (Ici 0)) (hwn_c : ContinuousOn w_n (Ici 0))
    (hwb_c : ContinuousOn w_b (Ici 0))
    (hwm : LocallyIntegrableOn w_m (Ici 0) volume)
    (hwn : LocallyIntegrableOn w_n (Ici 0) volume)
    (hwb : LocallyIntegrableOn w_b (Ici 0) volume)
    (hwm0 : w_m 0 = 0) (hwn_eq : ∀ x ≥ 0, w_n x = derivWithin g (Ici 0) x * w_m x)
    (hode : ∀ x > 0, HasDerivWithinAt
      (fun t ↦ Real.sqrt (1 + derivWithin g (Ici 0) t ^ 2) * w_m t)
      (c_x * derivWithin g (Ici 0) x - c_y +
        w_b x * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)) (Ici 0) x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (c_x • LocallyFiniteSignedMeasure.ofMeasure (volume.restrict (epigraphDomain g)) +
        weightedGraphDirac g w_m hg hwm).integral (partialX φ) +
      (c_y • LocallyFiniteSignedMeasure.ofMeasure (volume.restrict (epigraphDomain g)) +
        weightedGraphDirac g w_n hg hwn).integral (partialY φ) +
      (weightedGraphDirac g w_b hg hwb).integral φ +
      ∫ y in Ici (0 : ℝ), c_x * φ (0, y) = 0 := by
  have hpX := continuous_partialX hφ
  have hpX_c := hasCompactSupport_partialX hφ hφc
  have hpY := continuous_partialY hφ
  have hpY_c := hasCompactSupport_partialY hφ hφc
  have hφ0 := hφ.continuous
  rw [LocallyFiniteSignedMeasure.integral_add_measure
      (LocallyFiniteSignedMeasure.integrable_of_hasCompactSupport hpX hpX_c _)
      (LocallyFiniteSignedMeasure.integrable_of_hasCompactSupport hpX hpX_c _),
    LocallyFiniteSignedMeasure.integral_add_measure
      (LocallyFiniteSignedMeasure.integrable_of_hasCompactSupport hpY hpY_c _)
      (LocallyFiniteSignedMeasure.integrable_of_hasCompactSupport hpY hpY_c _),
    LocallyFiniteSignedMeasure.integral_smul_measure,
    LocallyFiniteSignedMeasure.integral_smul_measure,
    LocallyFiniteSignedMeasure.integral_ofMeasure,
    LocallyFiniteSignedMeasure.integral_ofMeasure,
    integral_epigraph_partialX hg hg0 hgnn hφ.contDiffOn hφc,
    integral_epigraph_partialY hg hgnn hφ hφc,
    integral_weightedGraphDirac hg hwm hpX hpX_c,
    integral_weightedGraphDirac hg hwn hpY hpY_c,
    integral_weightedGraphDirac hg hwb hφ0 hφc,
    MeasureTheory.integral_const_mul]
  obtain ⟨R, hR, hRsupp⟩ := exists_support_radius hφc
  have hout : ∀ x ≥ R, (x, g x) ∉ tsupport φ := fun x hx ↦
    hRsupp _ (Or.inl (hx.trans (le_abs_self x)))
  have hcut_gφ : ∫ x in Ici (0 : ℝ), derivWithin g (Ici 0) x * φ (x, g x) =
      ∫ x in (0 : ℝ)..R, derivWithin g (Ici 0) x * φ (x, g x) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), mul_zero]
  have hcut_φ : ∫ x in Ici (0 : ℝ), φ (x, g x) = ∫ x in (0 : ℝ)..R, φ (x, g x) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦
      image_eq_zero_of_notMem_tsupport (hout x hx)
  have hcut_wm : ∫ x in Ici (0 : ℝ),
      w_m x * partialX φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) =
      ∫ x in (0 : ℝ)..R,
        w_m x * partialX φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [partialX_eq_zero_of_notMem_tsupport (hout x hx), mul_zero, zero_mul]
  have hcut_wn : ∫ x in Ici (0 : ℝ),
      w_n x * partialY φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) =
      ∫ x in (0 : ℝ)..R,
        w_n x * partialY φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      have hpY0 : partialY φ (x, g x) = 0 := by
        rw [← partialR_eq_partialY_of_contDiff hφ (p := (x, g x)) (hgnn x (hR.le.trans hx))]
        exact partialR_eq_zero_of_notMem_tsupport (hgnn x (hR.le.trans hx)) (hout x hx)
      rw [hpY0, mul_zero, zero_mul]
  have hcut_wb : ∫ x in Ici (0 : ℝ),
      w_b x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) =
      ∫ x in (0 : ℝ)..R,
        w_b x * φ (x, g x) * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hout x hx), mul_zero, zero_mul]
  rw [hcut_gφ, hcut_φ, hcut_wm, hcut_wn, hcut_wb]
  set s : ℝ → ℝ := fun x ↦ Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)
  set F : ℝ → ℝ := fun x ↦ s x * w_m x
  set ψ : ℝ → ℝ := fun x ↦ φ (x, g x)
  have hgd_c : ContinuousOn (derivWithin g (Ici 0)) (Ici 0) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hs_c : ContinuousOn s (Ici 0) := (continuousOn_const.add (hgd_c.pow 2)).sqrt
  have hF_c : ContinuousOn F (Ici 0) := hs_c.mul hwm_c
  have hψ_c : ContinuousOn ψ (Ici 0) :=
    hφ0.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn) fun _ _ ↦ mem_univ _
  have hψ'_c : ContinuousOn (fun x ↦ partialX φ (x, g x) +
      derivWithin g (Ici 0) x * partialY φ (x, g x)) (Ici 0) :=
    (hpX.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn) fun _ _ ↦ mem_univ _).add
      (hgd_c.mul (hpY.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn)
        fun _ _ ↦ mem_univ _))
  have hF'_c : ContinuousOn (fun x ↦ c_x * derivWithin g (Ici 0) x - c_y + w_b x * s x)
      (Ici 0) := ((continuousOn_const.mul hgd_c).sub continuousOn_const).add (hwb_c.mul hs_c)
  have hψ_deriv : ∀ x ≥ 0, HasDerivWithinAt ψ
      (partialX φ (x, g x) + derivWithin g (Ici 0) x * partialY φ (x, g x)) (Ici 0) x := by
    intro x hx
    simpa [ψ, add_zero, partialR_eq_partialY_of_contDiff hφ (p := (x, g x)) (hgnn x hx)] using
      hasDerivWithinAt_comp_shear hg hgnn hφ.contDiffOn hx le_rfl
  have hibp : ∫ x in (0 : ℝ)..R,
      (F x * (partialX φ (x, g x) + derivWithin g (Ici 0) x * partialY φ (x, g x)) +
        (c_x * derivWithin g (Ici 0) x - c_y + w_b x * s x) * ψ x) = 0 := by
    have hprod_d : ∀ x ∈ Ioo 0 R, HasDerivWithinAt (fun t ↦ F t * ψ t)
        (F x * (partialX φ (x, g x) + derivWithin g (Ici 0) x * partialY φ (x, g x)) +
          (c_x * derivWithin g (Ici 0) x - c_y + w_b x * s x) * ψ x) (Ioi x) x := by
      intro x hx
      have hd := ((hode x hx.1).mul (hψ_deriv x hx.1.le)).mono
        (Ioi_subset_Ici_iff.mpr hx.1.le)
      exact hd.congr_deriv (by ring)
    have hint_prod : ContinuousOn (fun x ↦
        F x * (partialX φ (x, g x) + derivWithin g (Ici 0) x * partialY φ (x, g x)) +
          (c_x * derivWithin g (Ici 0) x - c_y + w_b x * s x) * ψ x) (Icc 0 R) :=
      ((hF_c.mul hψ'_c).add (hF'_c.mul hψ_c)).mono Icc_subset_Ici_self
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR.le
        ((hF_c.mul hψ_c).mono Icc_subset_Ici_self) hprod_d
        (hint_prod.intervalIntegrable_of_Icc hR.le)]
    simp [F, ψ, hwm0, image_eq_zero_of_notMem_tsupport (hout R le_rfl)]
  have hi_wm : IntervalIntegrable (fun x ↦ w_m x * partialX φ (x, g x) * s x) volume 0 R :=
    ((hwm_c.mul (hpX.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn)
      fun _ _ ↦ mem_univ _)).mul hs_c |>.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hi_wn : IntervalIntegrable (fun x ↦ w_n x * partialY φ (x, g x) * s x) volume 0 R :=
    ((hwn_c.mul (hpY.continuousOn.comp (continuousOn_id.prodMk hg.continuousOn)
      fun _ _ ↦ mem_univ _)).mul hs_c |>.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hi_gφ : IntervalIntegrable (fun x ↦ derivWithin g (Ici 0) x * ψ x) volume 0 R :=
    ((hgd_c.mul hψ_c).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hi_φ : IntervalIntegrable ψ volume 0 R :=
    (hψ_c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hi_wb : IntervalIntegrable (fun x ↦ w_b x * ψ x * s x) volume 0 R :=
    (((hwb_c.mul hψ_c).mul hs_c).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le
  have hcomb : (c_x * ∫ x in (0 : ℝ)..R, derivWithin g (Ici 0) x * ψ x) -
      (c_y * ∫ x in (0 : ℝ)..R, ψ x) +
      (∫ x in (0 : ℝ)..R, w_m x * partialX φ (x, g x) * s x) +
      (∫ x in (0 : ℝ)..R, w_n x * partialY φ (x, g x) * s x) +
      (∫ x in (0 : ℝ)..R, w_b x * ψ x * s x) =
      ∫ x in (0 : ℝ)..R,
        (F x * (partialX φ (x, g x) + derivWithin g (Ici 0) x * partialY φ (x, g x)) +
          (c_x * derivWithin g (Ici 0) x - c_y + w_b x * s x) * ψ x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi_gφ.const_mul c_x) (hi_φ.const_mul c_y),
      ← intervalIntegral.integral_add ((hi_gφ.const_mul c_x).sub (hi_φ.const_mul c_y)) hi_wm,
      ← intervalIntegral.integral_add
        (((hi_gφ.const_mul c_x).sub (hi_φ.const_mul c_y)).add hi_wm) hi_wn,
      ← intervalIntegral.integral_add
        ((((hi_gφ.const_mul c_x).sub (hi_φ.const_mul c_y)).add hi_wm).add hi_wn) hi_wb]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hR.le] at hx
    simp only [F, s, ψ, hwn_eq x hx.1]
    ring
  dsimp only [ψ, s] at hcomb hibp
  linarith [hcomb, hibp]

/-- Regular-singular Radon–Nikodym flux decomposition for a uniform epigraph bulk density plus a
weighted graph Dirac concentration layer. -/
theorem epigraph_flux_decomp {g w_ρ w f_Γ : ℝ → ℝ} {c_ρ c_f : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hc_ρ : 0 < c_ρ)
    (hw_ρ_li : LocallyIntegrableOn w_ρ (Ici 0) volume) (hw_ρ0 : ∀ x ≥ 0, 0 ≤ w_ρ x)
    (hf_Γ_c : ContinuousOn f_Γ (Ici 0)) (hw_li : LocallyIntegrableOn w (Ici 0) volume)
    (hw_eq : ∀ x ≥ 0, w x = w_ρ x * f_Γ x) :
    let Ω := epigraphDomain g
    let Γ := epigraphBoundary g
    let varrho := ENNReal.ofReal c_ρ • volume.restrict Ω + nonnegGraphDirac g w_ρ
    let m := (c_ρ * c_f) • LocallyFiniteSignedMeasure.ofMeasure (volume.restrict Ω) +
      weightedGraphDirac g w hg hw_li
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
  set μ₁ : Measure (ℝ × ℝ) := ENNReal.ofReal c_ρ • volume.restrict Ω
  set μ₂ : Measure (ℝ × ℝ) := nonnegGraphDirac g w_ρ
  have _ : IsFiniteMeasureOnCompacts μ₁ :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have _ : IsFiniteMeasureOnCompacts μ₂ := isFiniteMeasureOnCompacts_nonnegGraphDirac hg hw_ρ_li
  have _ : IsFiniteMeasureOnCompacts varrho :=
    ⟨fun _ hK ↦ by
      rw [show varrho = μ₁ + μ₂ from rfl, add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hμ₁_compl : μ₁ Ωᶜ = 0 := by
    rw [show μ₁ = ENNReal.ofReal c_ρ • volume.restrict Ω from rfl, smul_apply,
      Measure.restrict_apply hΩ_m.compl, compl_inter_self, measure_empty, smul_zero]
  have hμ₂_compl : μ₂ Γᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ (graphArcMeasure_compl_epigraphBoundary hg.continuousOn)
  have hf_li : LocallyIntegrable f varrho := by
    rw [locallyIntegrable_iff]; intro K hK
    refine IntegrableOn.add ?_ ?_
    · exact (continuousOn_const.integrableOn_compact hK).indicator hΩ_m
    · rw [IntegrableOn, integrable_indicator_iff hΓ_m, IntegrableOn,
        Measure.restrict_restrict hΓ_m]
      have hΓK : IsCompact (Γ ∩ K) := hK.inter_left (isClosed_epigraphBoundary hg.continuousOn)
      exact (hf_Γ_c.comp continuousOn_fst fun q (hq : q ∈ Γ ∩ K) ↦ hq.1.1).integrableOn_compact hΓK
  have hm_eq : m = LocallyFiniteSignedMeasure.withDensity varrho f hf_li := by
    set m₁ := (c_ρ * c_f) • LocallyFiniteSignedMeasure.ofMeasure (volume.restrict Ω)
    set m₂ := weightedGraphDirac g w hg hw_li
    have hm₁_Γ : m₁.posPart Γ = 0 ∧ m₁.negPart Γ = 0 := by
      have hΩΓ : (volume.restrict Ω) Γ = 0 := by
        rw [Measure.restrict_apply hΓ_m, hdisj.symm.inter_eq, measure_empty]
      rcases le_total 0 (c_ρ * c_f) with hc | hc
      · simp [m₁, LocallyFiniteSignedMeasure.posPart_smul_of_nonneg hc,
          LocallyFiniteSignedMeasure.negPart_smul_of_nonneg hc, hΩΓ]
      · simp [m₁, LocallyFiniteSignedMeasure.posPart_smul_of_nonpos hc,
          LocallyFiniteSignedMeasure.negPart_smul_of_nonpos hc, hΩΓ]
    have hm₂_Γc : m₂.posPart Γᶜ = 0 ∧ m₂.negPart Γᶜ = 0 :=
      ⟨withDensity_absolutelyContinuous _ _
        (graphArcMeasure_compl_epigraphBoundary hg.continuousOn),
        withDensity_absolutelyContinuous _ _
          (graphArcMeasure_compl_epigraphBoundary hg.continuousOn)⟩
    have hms₁₂ : m₁.posPart ⟂ₘ m₂.negPart := ⟨Γ, hΓ_m, hm₁_Γ.1, hm₂_Γc.2⟩
    have hms₂₁ : m₂.posPart ⟂ₘ m₁.negPart := ⟨Γᶜ, hΓ_m.compl, hm₂_Γc.1, by simpa using hm₁_Γ.2⟩
    have hw_ρ_aem : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (w_ρ p.1))
        (graphArcMeasure g) :=
      (locallyIntegrable_fst_graphArcMeasure hg hw_ρ_li).aestronglyMeasurable.aemeasurable
        |>.ennreal_ofReal
    have hf_Γ_aem : AEMeasurable (fun p : ℝ × ℝ ↦ f_Γ p.1) (graphArcMeasure g) :=
      (locallyIntegrable_fst_graphArcMeasure hg
        (hf_Γ_c.locallyIntegrableOn measurableSet_Ici)).aestronglyMeasurable.aemeasurable
    have hmem_ae := ae_mem_epigraphBoundary_graphArcMeasure hg.continuousOn
    have hf_aem : AEMeasurable f (graphArcMeasure g) :=
      hf_Γ_aem.congr (hmem_ae.mono fun p hp ↦ (hf_Γ p hp).symm)
    have hμ₁_wd (sgn : ℝ) : μ₁.withDensity (fun p ↦ ENNReal.ofReal (sgn * f p)) =
        ENNReal.ofReal (c_ρ * (sgn * c_f)) • volume.restrict Ω := by
      rw [show μ₁ = ENNReal.ofReal c_ρ • volume.restrict Ω from rfl, withDensity_smul_measure]
      have hae : (fun p ↦ ENNReal.ofReal (sgn * f p)) =ᵐ[volume.restrict Ω]
          fun _ ↦ ENNReal.ofReal (sgn * c_f) :=
        (ae_restrict_mem hΩ_m).mono fun p hp ↦ by dsimp only; rw [hf_Ω p hp]
      rw [withDensity_congr_ae hae, withDensity_const, smul_smul,
        ← ENNReal.ofReal_mul hc_ρ.le]
    have hμ₂_wd (sgn : ℝ) : μ₂.withDensity (fun p ↦ ENNReal.ofReal (sgn * f p)) =
        (graphArcMeasure g).withDensity (fun p ↦ ENNReal.ofReal (sgn * w p.1)) := by
      rw [show μ₂ = nonnegGraphDirac g w_ρ from rfl, nonnegGraphDirac_def,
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
        (graphArcMeasure g).withDensity (fun p ↦ ENNReal.ofReal (w p.1)) from rfl]
      congr 1
      rcases le_total 0 (c_ρ * c_f) with hc | hc
      · simp [m₁, LocallyFiniteSignedMeasure.posPart_smul_of_nonneg hc]
      · rw [show m₁ = (c_ρ * c_f) • LocallyFiniteSignedMeasure.ofMeasure (volume.restrict Ω)
            from rfl,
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
        (graphArcMeasure g).withDensity (fun p ↦ ENNReal.ofReal (-w p.1)) from rfl]
      congr 1
      rcases le_total 0 (c_ρ * c_f) with hc | hc
      · rw [show m₁ = (c_ρ * c_f) • LocallyFiniteSignedMeasure.ofMeasure (volume.restrict Ω)
            from rfl,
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

/-- Lebesgue-a.e. Radon–Nikodym densities for a uniform epigraph bulk measure plus a singular
boundary Dirac measure. -/
theorem epigraph_rnDeriv_volume_ae {g w_ρ : ℝ → ℝ} {c_ρ c_p : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hw_ρ : LocallyIntegrableOn w_ρ (Ici 0) volume)
    (hc_ρ : 0 ≤ c_ρ) (hc_p : 0 ≤ c_p) :
    let Ω := epigraphDomain g
    let varrho := ENNReal.ofReal c_ρ • volume.restrict Ω + nonnegGraphDirac g w_ρ
    let wp_meas := ENNReal.ofReal c_p • volume.restrict Ω
    ∀ᵐ p ∂volume, p ∉ epigraphBoundary g ∧
      (varrho.rnDeriv volume p).toReal = Ω.indicator (fun _ ↦ c_ρ) p ∧
      (wp_meas.rnDeriv volume p).toReal = Ω.indicator (fun _ ↦ c_p) p := by
  intro Ω varrho wp_meas
  have hΩ_m : MeasurableSet Ω := measurableSet_epigraphDomain hg.continuousOn
  have hΓ_m : MeasurableSet (epigraphBoundary g) := measurableSet_epigraphBoundary hg.continuousOn
  have hΓ_zero : volume (epigraphBoundary g) = 0 := volume_epigraphBoundary_eq_zero hg.continuousOn
  have _ : IsFiniteMeasureOnCompacts (nonnegGraphDirac g w_ρ) :=
    isFiniteMeasureOnCompacts_nonnegGraphDirac hg hw_ρ
  have hsing : nonnegGraphDirac g w_ρ ⟂ₘ (volume : Measure (ℝ × ℝ)) :=
    ⟨(epigraphBoundary g)ᶜ, hΓ_m.compl,
      withDensity_absolutelyContinuous _ _ (graphArcMeasure_compl_epigraphBoundary hg.continuousOn),
      by simpa using hΓ_zero⟩
  have hsmul_wd (c : ℝ) : ENNReal.ofReal c • volume.restrict Ω =
      volume.withDensity (Ω.indicator fun _ ↦ ENNReal.ofReal c) := by
    ext s hs
    rw [withDensity_apply _ hs, setLIntegral_indicator hΩ_m, setLIntegral_const,
      smul_apply, Measure.restrict_apply hs, smul_eq_mul, inter_comm]
  have hrn_smul (c : ℝ) : (ENNReal.ofReal c • volume.restrict Ω).rnDeriv volume =ᵐ[volume]
      Ω.indicator fun _ ↦ ENNReal.ofReal c := by
    rw [hsmul_wd c]
    exact Measure.rnDeriv_withDensity volume (measurable_const.indicator hΩ_m)
  have _ : IsFiniteMeasureOnCompacts (ENNReal.ofReal c_ρ • volume.restrict Ω) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have hrn_sing : (nonnegGraphDirac g w_ρ).rnDeriv volume =ᵐ[volume] 0 :=
    (Measure.rnDeriv_eq_zero _ _).mpr hsing
  have hrn_add := Measure.rnDeriv_add' (ENNReal.ofReal c_ρ • volume.restrict Ω)
    (nonnegGraphDirac g w_ρ) volume
  have hae_Γ : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ epigraphBoundary g := by
    rw [ae_iff]; convert hΓ_zero using 2; ext p; exact Classical.not_not
  filter_upwards [hae_Γ, hrn_add, hrn_smul c_ρ, hrn_smul c_p, hrn_sing] with p hpΓ hadd hρ hp h0
  refine ⟨hpΓ, ?_, ?_⟩
  · change ((ENNReal.ofReal c_ρ • volume.restrict Ω + nonnegGraphDirac g w_ρ).rnDeriv volume
        p).toReal = _
    rw [hadd, Pi.add_apply, hρ, h0, Pi.zero_apply, add_zero]
    by_cases hpΩ : p ∈ Ω <;> simp [hpΩ, ENNReal.toReal_ofReal hc_ρ]
  · change ((ENNReal.ofReal c_p • volume.restrict Ω).rnDeriv volume p).toReal = _
    rw [hp]
    by_cases hpΩ : p ∈ Ω <;> simp [hpΩ, ENNReal.toReal_ofReal hc_p]

/-- Vanishing of the weak polytropic entropy integral on any open bulk subset `U` where the
uniform epigraph density and pressure have strictly positive Lebesgue Radon–Nikodym derivatives,
for any $C^1$ compactly supported test function supported in `U`. -/
theorem epigraph_entropy_integral_zero {g w_ρ : ℝ → ℝ} {c_ρ c_p c_v γ : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (hg0 : g 0 = 0) (hgnn : ∀ x ≥ 0, 0 ≤ g x)
    (hw_ρ : LocallyIntegrableOn w_ρ (Ici 0) volume) (hc_ρ : 0 < c_ρ) (hc_p : 0 ≤ c_p)
    {u v : ℝ × ℝ → ℝ} (hu : ∀ p ∈ epigraphDomain g, u p = c_v)
    (hv : ∀ p ∈ epigraphDomain g, v p = 0)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_pos : ∀ᵐ p ∂(volume.restrict U),
      0 < ((ENNReal.ofReal c_ρ • volume.restrict (epigraphDomain g) +
            nonnegGraphDirac g w_ρ).rnDeriv volume p).toReal ∧
      0 < ((ENNReal.ofReal c_p • volume.restrict (epigraphDomain g)).rnDeriv volume p).toReal)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ p in U, ((ENNReal.ofReal c_ρ • volume.restrict (epigraphDomain g) +
          nonnegGraphDirac g w_ρ).rnDeriv volume p).toReal *
        Real.log (((ENNReal.ofReal c_p • volume.restrict (epigraphDomain g)).rnDeriv
          volume p).toReal /
          ((ENNReal.ofReal c_ρ • volume.restrict (epigraphDomain g) +
            nonnegGraphDirac g w_ρ).rnDeriv volume p).toReal ^ γ) *
        (u p * partialX φ p + v p * partialY φ p) = 0 := by
  let Ω := epigraphDomain g
  let varrho := ENNReal.ofReal c_ρ • volume.restrict Ω + nonnegGraphDirac g w_ρ
  let wp_meas := ENNReal.ofReal c_p • volume.restrict Ω
  have hClosed := isClosed_epigraphClosed hg.continuousOn
  have hae_closed : ∀ᵐ p ∂(volume.restrict U), p ∈ epigraphClosed g := by
    filter_upwards [hU_pos,
      ae_restrict_of_ae (epigraph_rnDeriv_volume_ae hg hw_ρ hc_ρ.le hc_p)] with p hp1 hp2
    by_contra hnc
    have hpΩ : p ∉ Ω := fun hp ↦ hnc ⟨hp.1, hp.2.le⟩
    have h0 : (varrho.rnDeriv volume p).toReal = 0 := by
      rw [hp2.2.1, indicator_of_notMem hpΩ]
    linarith [hp1.1]
  have hW_open : IsOpen (U ∩ (epigraphClosed g)ᶜ) := hU_open.inter hClosed.isOpen_compl
  have hW_null : volume (U ∩ (epigraphClosed g)ᶜ) = 0 := by
    have h1 : (volume.restrict U) (epigraphClosed g)ᶜ = 0 := ae_iff.mp hae_closed
    rwa [Measure.restrict_apply hClosed.isOpen_compl.measurableSet, inter_comm] at h1
  have hW_empty : U ∩ (epigraphClosed g)ᶜ = ∅ :=
    (hW_open.measure_eq_zero_iff (μ := volume)).mp hW_null
  have hU_closed : U ⊆ epigraphClosed g := by
    intro p hpU
    by_contra hnc
    exact (Set.ext_iff.mp hW_empty p).mp ⟨hpU, hnc⟩
  have hU_sub : U ⊆ Ω := by
    intro p hpU
    obtain ⟨hx, hy⟩ := hU_closed hpU
    refine ⟨hx, lt_of_le_of_ne hy fun heq ↦ ?_⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hU_open p hpU
    have hmem : (p.1, p.2 - r / 2) ∈ U := hrsub <| by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr),
        max_eq_right (half_pos hr).le]
      exact half_lt_self hr
    linarith [(hU_closed hmem).2]
  have hφ_g (x : ℝ) : φ (x, g x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    exact absurd (hU_sub (hφU h)).2 (lt_irrefl (g x))
  have hφ_0 (y : ℝ) : φ (0, y) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hU_open (0, y) (hφU h)
    have hmem : (-r / 2, y) ∈ U := hrsub <| by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hdiv : |-r / 2 - 0| = r / 2 := by
        rw [sub_zero, show (-r / 2 : ℝ) = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr)]
      rw [hdiv, max_eq_left (half_pos hr).le]
      exact half_lt_self hr
    linarith [(hU_sub hmem).1]
  let C : ℝ := c_ρ * Real.log (c_p / c_ρ ^ γ) * c_v
  have hae_eq : (fun p ↦ (varrho.rnDeriv volume p).toReal *
        Real.log ((wp_meas.rnDeriv volume p).toReal / (varrho.rnDeriv volume p).toReal ^ γ) *
        (u p * partialX φ p + v p * partialY φ p)) =ᵐ[volume.restrict U]
      fun p ↦ C * partialX φ p := by
    filter_upwards [ae_restrict_mem hU_open.measurableSet,
      ae_restrict_of_ae (epigraph_rnDeriv_volume_ae hg hw_ρ hc_ρ.le hc_p)] with p hpU hp
    have hpΩ : p ∈ Ω := hU_sub hpU
    rw [hp.2.1, hp.2.2, indicator_of_mem hpΩ, indicator_of_mem hpΩ, hu p hpΩ, hv p hpΩ]
    dsimp only [C]
    ring
  rw [integral_congr_ae hae_eq, integral_const_mul]
  have hind_eq : U.indicator (partialX φ) = Ω.indicator (partialX φ) := by
    ext p
    by_cases hpU : p ∈ U
    · simp [hpU, hU_sub hpU]
    · have hpX0 : partialX φ p = 0 := partialX_eq_zero_of_notMem_tsupport fun h ↦ hpU (hφU h)
      by_cases hpΩ : p ∈ Ω
      · simp [hpU, hpΩ, hpX0]
      · simp [hpU, hpΩ]
  rw [← integral_indicator hU_open.measurableSet, hind_eq,
    integral_indicator (measurableSet_epigraphDomain hg.continuousOn),
    integral_epigraph_partialX hg hg0 hgnn hφ.contDiffOn hφc]
  have hi1 : ∫ x in Ici (0 : ℝ), derivWithin g (Ici 0) x * φ (x, g x) = 0 := by
    simp [hφ_g]
  have hi2 : ∫ y in Ici (0 : ℝ), φ (0, y) = 0 := by
    simp [hφ_0]
  rw [hi1, hi2, sub_zero, mul_zero]

end Papers.arxiv_2508_16909
end
