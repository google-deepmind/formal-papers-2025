module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Getter, "Digital implementations of
   deep feature extractors are intrinsically informative", arXiv:2502.15004 (v3),
   https://arxiv.org/abs/2502.15004, DOI: https://doi.org/10.1109/SampTA64769.2025.11133552.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.PlancherelMeasure
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_1.FourierLCA
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# LCA Plancherel Unitary Extension and $L^1 \cap L^2$ Agreement

This module formalizes the Plancherel foundation of Section III.A of Max Getter,
*"Digital implementations of deep feature extractors are intrinsically informative"*
(`arXiv:2502.15004v3`):

1. **Unitary Plancherel equivalence** (`lcaFourierIsometry`, `lcaFourierEquiv`,
   `isPlancherelMeasure_plancherelMeasure`): extends the $L^1$ Fourier transform
   $\widehat{f}(\xi) = \int_G f(x)\,\overline{\xi(x)}\,\mathrm{d}\mu_G(x)$ from compactly supported
   continuous functions $C_c(G, \mathbb{C})$ to a surjective unitary isomorphism
   $\mathcal{F} : L^2(G, \mu_G) \simeq_{\mathbb{C}} L^2(\widehat{G}, \mu_{\widehat{G}})$, where
   $\mu_{\widehat{G}} = \text{`PontryaginDual.plancherelMeasure μG`}$ is the canonical Plancherel
   Haar measure on the Pontryagin dual $\widehat{G}$.
2. **Agreement on $L^1(G) \cap L^2(G)$ and character modulation** (`lcaFourierEquiv_toLp_ae`,
   `memLp_two_l1FourierTransform`, `integral_norm_sq_l1FourierTransform_of_memLp`, `charMulLp`,
   `lcaFourierEquiv_charMulLp_ae`): proves that $\mathcal{F}f = \widehat{f}$ almost everywhere for
   all $f \in L^1(G) \cap L^2(G)$ and $\mathcal{F}(\xi_0 f)(\xi) = (\mathcal{F}f)(\xi_0^{-1}\xi)$.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2502_15004

universe u

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-! ### Section 1: Unitary Plancherel Equivalence on $L^2(G)$ -/

section PlancherelEquiv

variable (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
/-- Every compactly supported continuous function `f : C_c(G, ℂ)` belongs to `L^2(G, μG)` when `μG`
is finite on compacts. -/
lemma memLp_cc [IsFiniteMeasureOnCompacts μG] (f : C_c(G, ℂ)) :
    MemLp (f : G → ℂ) 2 μG :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

/-- For every `f : C_c(G, ℂ)`, its $L^1$ Fourier transform belongs to
`L^2(PontryaginDual G, plancherelMeasure μG)`. -/
lemma memLp_cc_l1FourierTransform (f : C_c(G, ℂ)) :
    MemLp (PontryaginDual.l1FourierTransform μG f) 2 (PontryaginDual.plancherelMeasure μG) := by
  have hint := PontryaginDual.integrable_norm_sq_l1FourierTransform μG f
  have hcont : Continuous (PontryaginDual.l1FourierTransform μG f) :=
    PontryaginDual.continuous_l1FourierTransform
      (f.continuous.integrable_of_hasCompactSupport (μ := μG) f.hasCompactSupport)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  exact hint

/-- The $L^2$ norm squared of `hf.toLp f` equals `∫ x, ‖f x‖ ^ 2 ∂μ`. -/
theorem norm_sq_toLp_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) (hf.toLp f) (hf.toLp f)
  have hre := congrArg RCLike.re h
  rw [inner_self_eq_norm_sq] at hre
  rw [hre]
  have hint : Integrable (fun x ↦ ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℂ) μ :=
    L2.integrable_inner (hf.toLp f) (hf.toLp f)
  have hcomm := RCLike.reCLM (K := ℂ).integral_comp_comm hint
  change (∫ x, RCLike.re ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℂ ∂μ) =
    RCLike.re (∫ x, ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℂ ∂μ) at hcomm
  rw [← hcomm]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, inner_self_eq_norm_sq]

/-- Linear embedding of `C_c(G, ℂ)` into `Lp ℂ 2 μG`. -/
@[expose] def ccToLp : C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 μG where
  toFun f := (memLp_cc μG f).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_cc μG (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_cc μG f).toLp f) ((memLp_cc μG g).toLp g),
      (memLp_cc μG f).coeFn_toLp, (memLp_cc μG g).coeFn_toLp] with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg, CompactlySupportedContinuousMap.coe_add, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_cc μG (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_cc μG f).toLp f),
      (memLp_cc μG f).coeFn_toLp] with x hcf hsmul hf
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf,
      CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply]

/-- Linear map sending `f : C_c(G, ℂ)` to its $L^1$ Fourier transform in
`Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)`. -/
def ccToDualLp :
    C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 (PontryaginDual.plancherelMeasure μG) where
  toFun f := (memLp_cc_l1FourierTransform μG f).toLp (PontryaginDual.l1FourierTransform μG f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_cc_l1FourierTransform μG (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_cc_l1FourierTransform μG f).toLp _)
        ((memLp_cc_l1FourierTransform μG g).toLp _),
      (memLp_cc_l1FourierTransform μG f).coeFn_toLp,
      (memLp_cc_l1FourierTransform μG g).coeFn_toLp] with χ hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    have hfi := PontryaginDual.integrable_mul_star_char
      (f.continuous.integrable_of_hasCompactSupport (μ := μG) f.hasCompactSupport) χ
    have hgi := PontryaginDual.integrable_mul_star_char
      (g.continuous.integrable_of_hasCompactSupport (μ := μG) g.hasCompactSupport) χ
    simp only [PontryaginDual.l1FourierTransform_def, CompactlySupportedContinuousMap.coe_add,
      Pi.add_apply, add_mul]
    exact integral_add hfi hgi
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_cc_l1FourierTransform μG (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_cc_l1FourierTransform μG f).toLp _),
      (memLp_cc_l1FourierTransform μG f).coeFn_toLp] with χ hcf hsmul hf
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf]
    simp only [PontryaginDual.l1FourierTransform_def, CompactlySupportedContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c _

/-- On `C_c(G, ℂ)`, `ccToDualLp μG` preserves the $L^2$ norm. -/
private lemma norm_ccToDualLp (f : C_c(G, ℂ)) :
    ‖ccToDualLp μG f‖ = ‖ccToLp μG f‖ := by
  have hsq : ‖ccToDualLp μG f‖ ^ 2 = ‖ccToLp μG f‖ ^ 2 := by
    dsimp [ccToDualLp, ccToLp]
    rw [norm_sq_toLp_eq_integral, norm_sq_toLp_eq_integral,
      PontryaginDual.integral_norm_sq_l1FourierTransform_eq μG f]
  nlinarith [norm_nonneg (ccToDualLp μG f), norm_nonneg (ccToLp μG f)]

/-- If two compactly supported continuous functions have the same class in `Lp ℂ 2 μG`, their
Fourier transforms have the same class in `Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)`. -/
private lemma ccToDualLp_eq_of_ccToLp_eq {f g : C_c(G, ℂ)}
    (h : ccToLp μG f = ccToLp μG g) :
    ccToDualLp μG f = ccToDualLp μG g := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, norm_ccToDualLp, map_sub, h, sub_self, norm_zero]

/-- The linear isometry defined on the dense submodule `LinearMap.range (ccToLp μG)` of
`Lp ℂ 2 μG`. -/
def ccRangeFourierIsometry :
    LinearMap.range (ccToLp μG) →ₗᵢ[ℂ] Lp ℂ 2 (PontryaginDual.plancherelMeasure μG) where
  toFun u := ccToDualLp μG u.2.choose
  map_add' u v := by
    have h : ccToLp μG (u + v).2.choose = ccToLp μG (u.2.choose + v.2.choose) := by
      rw [(u + v).2.choose_spec, map_add, u.2.choose_spec, v.2.choose_spec]; rfl
    rw [ccToDualLp_eq_of_ccToLp_eq μG h, map_add]
  map_smul' c u := by
    have h : ccToLp μG (c • u).2.choose = ccToLp μG (c • u.2.choose) := by
      rw [(c • u).2.choose_spec, map_smul, u.2.choose_spec]; rfl
    rw [RingHom.id_apply, ccToDualLp_eq_of_ccToLp_eq μG h, map_smul]
  norm_map' u := by
    change ‖ccToDualLp μG u.2.choose‖ = ‖u.1‖
    rw [norm_ccToDualLp, u.2.choose_spec]

private lemma ccRangeFourierIsometry_apply (f : C_c(G, ℂ)) :
    ccRangeFourierIsometry μG ⟨ccToLp μG f, ⟨f, rfl⟩⟩ = ccToDualLp μG f :=
  ccToDualLp_eq_of_ccToLp_eq μG
    (⟨ccToLp μG f, ⟨f, rfl⟩⟩ : LinearMap.range (ccToLp μG)).2.choose_spec

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma denseRange_ccRange_subtypeL :
    DenseRange (LinearMap.range (ccToLp μG)).subtypeL := by
  have hdense : Dense {u : Lp ℂ 2 μG |
      ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ u =ᵐ[μG] f} :=
    Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)
  refine hdense.mono ?_
  rintro u ⟨f, hfc, hfs, huf⟩
  refine ⟨⟨ccToLp μG ⟨⟨f, hfc⟩, hfs⟩, ⟨⟨⟨f, hfc⟩, hfs⟩, rfl⟩⟩, ?_⟩
  apply Lp.ext
  exact (memLp_cc μG ⟨⟨f, hfc⟩, hfs⟩).coeFn_toLp.trans huf.symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.Regular] in
private lemma isUniformInducing_ccRange_subtypeL :
    IsUniformInducing (LinearMap.range (ccToLp μG)).subtypeL :=
  (LinearMap.range (ccToLp μG)).subtypeₗᵢ.isometry.isUniformInducing

/-- The continuous linear extension of the $L^1$ Fourier transform from `C_c(G, ℂ)` to
`Lp ℂ 2 μG`. -/
def lcaFourierCLM :
    Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 (PontryaginDual.plancherelMeasure μG) :=
  (ccRangeFourierIsometry μG).toContinuousLinearMap.extend (LinearMap.range (ccToLp μG)).subtypeL

private lemma lcaFourierCLM_cc (f : C_c(G, ℂ)) :
    lcaFourierCLM μG (ccToLp μG f) = ccToDualLp μG f := by
  change (ccRangeFourierIsometry μG).toContinuousLinearMap.extend
    (LinearMap.range (ccToLp μG)).subtypeL
    ((LinearMap.range (ccToLp μG)).subtypeL ⟨ccToLp μG f, ⟨f, rfl⟩⟩) = ccToDualLp μG f
  rw [ContinuousLinearMap.extend_eq _ (denseRange_ccRange_subtypeL μG)
    (isUniformInducing_ccRange_subtypeL μG)]
  exact ccRangeFourierIsometry_apply μG f

/-- The Plancherel linear isometry `Lp ℂ 2 μG →ₗᵢ[ℂ] Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)`
extending `PontryaginDual.l1FourierTransform μG` on `C_c(G, ℂ)`. -/
def lcaFourierIsometry :
    Lp ℂ 2 μG →ₗᵢ[ℂ] Lp ℂ 2 (PontryaginDual.plancherelMeasure μG) where
  toLinearMap := (lcaFourierCLM μG).toLinearMap
  norm_map' := by
    intro x
    refine (denseRange_ccRange_subtypeL μG).induction_on x
      (isClosed_eq (continuous_norm.comp (lcaFourierCLM μG).continuous) continuous_norm) ?_
    rintro ⟨_, ⟨f, rfl⟩⟩
    change ‖lcaFourierCLM μG (ccToLp μG f)‖ = ‖ccToLp μG f‖
    rw [lcaFourierCLM_cc, norm_ccToDualLp]

/-- On every compactly supported continuous function `f : C_c(G, ℂ)`, `lcaFourierIsometry μG`
agrees almost everywhere with `PontryaginDual.l1FourierTransform μG f`. -/
theorem lcaFourierIsometry_cc_ae (f : C_c(G, ℂ)) :
    (lcaFourierIsometry μG ((f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f) :
      PontryaginDual G → ℂ) =ᵐ[PontryaginDual.plancherelMeasure μG]
    PontryaginDual.l1FourierTransform μG f := by
  change (lcaFourierCLM μG (ccToLp μG f) : PontryaginDual G → ℂ) =ᵐ[_] _
  rw [lcaFourierCLM_cc]
  exact (memLp_cc_l1FourierTransform μG f).coeFn_toLp

/-- Weighting `plancherelMeasure μG` by an integrable nonnegative real density produces an inner
regular finite measure. -/
private lemma innerRegular_withDensity_of_integrable {w : PontryaginDual G → ℝ}
    (hw_nonneg : ∀ χ, 0 ≤ w χ)
    (hw : Integrable w (PontryaginDual.plancherelMeasure μG)) :
    ((PontryaginDual.plancherelMeasure μG).withDensity
      (fun χ ↦ ENNReal.ofReal (w χ))).InnerRegular := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let g : PontryaginDual G → ℝ≥0∞ := fun χ ↦ ENNReal.ofReal (w χ)
  have hg_lt : ∫⁻ χ, g χ ∂μDual ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal (.of_forall hw_nonneg)).mp hw.2).ne
  refine ⟨fun A hA r hr ↦ ?_⟩
  rw [withDensity_apply _ hA] at hr
  have hε : (∫⁻ χ in A, g χ ∂μDual - r) / 2 ≠ 0 :=
    (ENNReal.half_pos (tsub_pos_of_lt hr).ne').ne'
  obtain ⟨s, hs_meas, hs_fin, hs_tail⟩ := exists_setLIntegral_compl_lt hg_lt hε
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg_lt hε
  have hsA_meas : MeasurableSet (s ∩ A) := hs_meas.inter hA
  have hsA_fin : μDual (s ∩ A) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt hs_fin).ne
  obtain ⟨K, hKsA, hK_comp, hdiff_lt⟩ :=
    hsA_meas.exists_isCompact_sdiff_lt hsA_fin hδ_pos.ne'
  have hKA : K ⊆ A := hKsA.trans inter_subset_right
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  refine ⟨K, hKA, hK_comp, ?_⟩
  rw [withDensity_apply _ hK_meas]
  have hsub : A \ K ⊆ sᶜ ∪ ((s ∩ A) \ K) := fun χ ⟨hχA, hχK⟩ ↦ by
    by_cases hχs : χ ∈ s
    · exact Or.inr ⟨⟨hχs, hχA⟩, hχK⟩
    · exact Or.inl hχs
  have hdiff_int : ∫⁻ χ in A \ K, g χ ∂μDual < ∫⁻ χ in A, g χ ∂μDual - r := calc
    ∫⁻ χ in A \ K, g χ ∂μDual
        ≤ ∫⁻ χ in sᶜ ∪ ((s ∩ A) \ K), g χ ∂μDual := lintegral_mono_set hsub
    _ ≤ (∫⁻ χ in sᶜ, g χ ∂μDual) + ∫⁻ χ in (s ∩ A) \ K, g χ ∂μDual :=
          lintegral_union_le _ _ _
    _ < (∫⁻ χ in A, g χ ∂μDual - r) / 2 + (∫⁻ χ in A, g χ ∂μDual - r) / 2 :=
          ENNReal.add_lt_add hs_tail (hδ _ hdiff_lt)
    _ = ∫⁻ χ in A, g χ ∂μDual - r := ENNReal.add_halves _
  have hadd : ∫⁻ χ in A, g χ ∂μDual =
      (∫⁻ χ in K, g χ ∂μDual) + ∫⁻ χ in A \ K, g χ ∂μDual := by
    rw [← lintegral_union (hA.diff hK_meas) disjoint_sdiff_self_right,
      union_sdiff_cancel hKA]
  have hlt := ENNReal.add_lt_add_left (a := r)
    (lt_top_iff_ne_top.mp (hr.trans_le le_top)) hdiff_int
  rw [add_tsub_cancel_of_le hr.le, hadd] at hlt
  exact lt_of_add_lt_add_right hlt

/-- Any integrable real function on `PontryaginDual G` whose character integrals all vanish is
almost everywhere zero with respect to `plancherelMeasure μG`. -/
private lemma ae_eq_zero_of_forall_integral_char_mul_eq_zero_real
    {w : PontryaginDual G → ℝ}
    (hw : Integrable w (PontryaginDual.plancherelMeasure μG))
    (hchar : ∀ g : G,
      ∫ χ, (w χ : ℂ) * (χ g : ℂ) ∂(PontryaginDual.plancherelMeasure μG) = 0) :
    w =ᵐ[PontryaginDual.plancherelMeasure μG] 0 := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let w₁ : PontryaginDual G → ℝ := fun χ ↦ max (w χ) 0
  let w₂ : PontryaginDual G → ℝ := fun χ ↦ max (-w χ) 0
  have hw₁_nonneg (χ : PontryaginDual G) : 0 ≤ w₁ χ := le_max_right _ _
  have hw₂_nonneg (χ : PontryaginDual G) : 0 ≤ w₂ χ := le_max_right _ _
  have hw₁_int : Integrable w₁ μDual := hw.sup (integrable_zero _ _ _)
  have hw₂_int : Integrable w₂ μDual := hw.neg.sup (integrable_zero _ _ _)
  have hw_decomp (χ : PontryaginDual G) : w₁ χ - w₂ χ = w χ := by
    dsimp [w₁, w₂]
    rcases le_total 0 (w χ) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hfin₁ : IsFiniteMeasure (μDual.withDensity fun χ ↦ ENNReal.ofReal (w₁ χ)) :=
    isFiniteMeasure_withDensity
      ((hasFiniteIntegral_iff_ofReal (.of_forall hw₁_nonneg)).mp hw₁_int.2).ne
  have hfin₂ : IsFiniteMeasure (μDual.withDensity fun χ ↦ ENNReal.ofReal (w₂ χ)) :=
    isFiniteMeasure_withDensity
      ((hasFiniteIntegral_iff_ofReal (.of_forall hw₂_nonneg)).mp hw₂_int.2).ne
  let σ₁ : FiniteMeasure (PontryaginDual G) :=
    ⟨μDual.withDensity fun χ ↦ ENNReal.ofReal (w₁ χ), hfin₁⟩
  let σ₂ : FiniteMeasure (PontryaginDual G) :=
    ⟨μDual.withDensity fun χ ↦ ENNReal.ofReal (w₂ χ), hfin₂⟩
  have _ : σ₁.toMeasure.InnerRegular :=
    innerRegular_withDensity_of_integrable μG hw₁_nonneg hw₁_int
  have _ : σ₂.toMeasure.InnerRegular :=
    innerRegular_withDensity_of_integrable μG hw₂_nonneg hw₂_int
  have hσ_eq : σ₁ = σ₂ := by
    refine PontryaginDual.ext_finiteMeasure_of_forall_integral_char_eq fun g ↦ ?_
    have hside {u : PontryaginDual G → ℝ} (hu_nonneg : ∀ χ, 0 ≤ u χ) (hu : Integrable u μDual) :
        ∫ χ, (χ g : ℂ) ∂(μDual.withDensity fun χ ↦ ENNReal.ofReal (u χ)) =
          ∫ χ, (u χ : ℂ) * (χ g : ℂ) ∂μDual := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hu.aemeasurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (.of_forall fun χ ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hu_nonneg χ), Complex.real_smul])
    have h1 := hside hw₁_nonneg hw₁_int
    have h2 := hside hw₂_nonneg hw₂_int
    have hsub : (∫ χ, (w₁ χ : ℂ) * (χ g : ℂ) ∂μDual) - ∫ χ, (w₂ χ : ℂ) * (χ g : ℂ) ∂μDual = 0 :=
      (integral_sub (MeasureTheory.integrable_mul_char μDual hw₁_int.ofReal g)
        (MeasureTheory.integrable_mul_char μDual hw₂_int.ofReal g)).symm.trans <|
        (integral_congr_ae (.of_forall fun χ ↦ by
          change (w₁ χ : ℂ) * (χ g : ℂ) - (w₂ χ : ℂ) * (χ g : ℂ) = (w χ : ℂ) * (χ g : ℂ)
          rw [← sub_mul, ← Complex.ofReal_sub, hw_decomp χ])).trans (hchar g)
    exact h1.trans ((sub_eq_zero.mp hsub).trans h2.symm)
  refine hw.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
  have hset₁ : ∫ χ in s, w₁ χ ∂μDual = (σ₁.toMeasure s).toReal := by
    change ∫ χ in s, w₁ χ ∂μDual =
      ((μDual.withDensity fun χ ↦ ENNReal.ofReal (w₁ χ)) s).toReal
    rw [withDensity_apply _ hs]
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall hw₁_nonneg)
      hw₁_int.aestronglyMeasurable.restrict
  have hset₂ : ∫ χ in s, w₂ χ ∂μDual = (σ₂.toMeasure s).toReal := by
    change ∫ χ in s, w₂ χ ∂μDual =
      ((μDual.withDensity fun χ ↦ ENNReal.ofReal (w₂ χ)) s).toReal
    rw [withDensity_apply _ hs]
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall hw₂_nonneg)
      hw₂_int.aestronglyMeasurable.restrict
  have hsub : ∫ χ in s, w χ ∂μDual = (∫ χ in s, w₁ χ ∂μDual) - ∫ χ in s, w₂ χ ∂μDual := by
    rw [← integral_sub hw₁_int.integrableOn hw₂_int.integrableOn]
    exact integral_congr_ae (.of_forall fun χ ↦ (hw_decomp χ).symm)
  rw [hsub, hset₁, hset₂, hσ_eq, sub_self]

/-- Any integrable complex function on `PontryaginDual G` whose character integrals all vanish is
almost everywhere zero with respect to `plancherelMeasure μG`. -/
private lemma ae_eq_zero_of_forall_integral_char_mul_eq_zero
    {φ : PontryaginDual G → ℂ}
    (hφ : Integrable φ (PontryaginDual.plancherelMeasure μG))
    (hchar : ∀ g : G,
      ∫ χ, (χ g : ℂ) * φ χ ∂(PontryaginDual.plancherelMeasure μG) = 0) :
    φ =ᵐ[PontryaginDual.plancherelMeasure μG] 0 := by
  let μDual := PontryaginDual.plancherelMeasure μG
  have hφ_star : Integrable (fun χ ↦ star (φ χ)) μDual :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ
  have hchar_star (g : G) : ∫ χ, (χ g : ℂ) * star (φ χ) ∂μDual = 0 := by
    have hinv := congrArg star (hchar g⁻¹)
    rw [star_zero, RCLike.star_def, ← integral_conj] at hinv
    refine (integral_congr_ae (.of_forall fun χ ↦ ?_)).trans hinv
    change (χ g : ℂ) * star (φ χ) = star ((χ g⁻¹ : ℂ) * φ χ)
    have hc : star (χ g⁻¹ : ℂ) = (χ g : ℂ) := by
      rw [map_inv, Circle.coe_inv_eq_conj, RCLike.star_def, RCLike.conj_conj]
    rw [star_mul', hc]
  have hre_char (g : G) : ∫ χ, ((φ χ).re : ℂ) * (χ g : ℂ) ∂μDual = 0 := by
    have h1 : Integrable (fun χ ↦ (χ g : ℂ) * φ χ) μDual :=
      (MeasureTheory.integrable_mul_char μDual hφ g).congr
        (.of_forall fun χ ↦ mul_comm _ _)
    have h2 : Integrable (fun χ ↦ (χ g : ℂ) * star (φ χ)) μDual :=
      (MeasureTheory.integrable_mul_char μDual hφ_star g).congr
        (.of_forall fun χ ↦ mul_comm _ _)
    have hadd : ∫ χ, ((χ g : ℂ) * φ χ + (χ g : ℂ) * star (φ χ)) ∂μDual = 0 := by
      rw [integral_add h1 h2, hchar g, hchar_star g, add_zero]
    have hmul : ∫ χ, ((2 : ℂ)⁻¹ * ((χ g : ℂ) * φ χ + (χ g : ℂ) * star (φ χ))) ∂μDual = 0 := by
      rw [integral_const_mul, hadd, mul_zero]
    refine (integral_congr_ae (.of_forall fun χ ↦ ?_)).trans hmul
    rw [Complex.re_eq_add_conj, RCLike.star_def]
    ring
  have him_char (g : G) : ∫ χ, ((φ χ).im : ℂ) * (χ g : ℂ) ∂μDual = 0 := by
    have h1 : Integrable (fun χ ↦ (χ g : ℂ) * φ χ) μDual :=
      (MeasureTheory.integrable_mul_char μDual hφ g).congr
        (.of_forall fun χ ↦ mul_comm _ _)
    have h2 : Integrable (fun χ ↦ (χ g : ℂ) * star (φ χ)) μDual :=
      (MeasureTheory.integrable_mul_char μDual hφ_star g).congr
        (.of_forall fun χ ↦ mul_comm _ _)
    have hsub : ∫ χ, ((χ g : ℂ) * φ χ - (χ g : ℂ) * star (φ χ)) ∂μDual = 0 := by
      rw [integral_sub h1 h2, hchar g, hchar_star g, sub_zero]
    have hmul :
        ∫ χ, ((2 * Complex.I : ℂ)⁻¹ * ((χ g : ℂ) * φ χ - (χ g : ℂ) * star (φ χ))) ∂μDual = 0 := by
      rw [integral_const_mul, hsub, mul_zero]
    refine (integral_congr_ae (.of_forall fun χ ↦ ?_)).trans hmul
    rw [Complex.im_eq_sub_conj, RCLike.star_def]
    ring
  have hre_ae := ae_eq_zero_of_forall_integral_char_mul_eq_zero_real μG
    (Complex.reCLM.integrable_comp hφ) hre_char
  have him_ae := ae_eq_zero_of_forall_integral_char_mul_eq_zero_real μG
    (Complex.imCLM.integrable_comp hφ) him_char
  filter_upwards [hre_ae, him_ae] with χ hre him
  exact Complex.ext hre him

omit [CommGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
/-- Left translation of `f : C_c(G, ℂ)` by `g⁻¹`. -/
private def translateCC (g : G) (f : C_c(G, ℂ)) : C_c(G, ℂ) :=
  ⟨⟨fun x ↦ f (g⁻¹ * x), f.continuous.comp (continuous_const_mul g⁻¹)⟩,
    f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩

/-- Any `ψ : Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)` orthogonal to the range of
`lcaFourierIsometry μG` is zero. -/
private lemma eq_zero_of_forall_inner_lcaFourierIsometry_eq_zero
    (ψ : Lp ℂ 2 (PontryaginDual.plancherelMeasure μG))
    (hψ : ∀ u : Lp ℂ 2 μG, ⟪lcaFourierIsometry μG u, ψ⟫_ℂ = 0) :
    ψ = 0 := by
  let μDual := PontryaginDual.plancherelMeasure μG
  have hmul_zero (f : C_c(G, ℂ)) :
      (fun χ ↦ star (PontryaginDual.l1FourierTransform μG f χ) * ψ χ) =ᵐ[μDual] 0 := by
    let φ : PontryaginDual G → ℂ :=
      fun χ ↦ star (PontryaginDual.l1FourierTransform μG f χ) * ψ χ
    have hφ_int : Integrable φ μDual := by
      have h1 : MemLp (fun χ ↦ star (PontryaginDual.l1FourierTransform μG f χ)) 2 μDual :=
        Complex.conjLIE.isometry.lipschitzWith.comp_memLp (by simp)
          (memLp_cc_l1FourierTransform μG f)
      exact h1.integrable_mul (Lp.memLp ψ)
    refine ae_eq_zero_of_forall_integral_char_mul_eq_zero μG hφ_int fun g ↦ ?_
    have horth := hψ (ccToLp μG (translateCC g f))
    rw [L2.inner_def] at horth
    rw [← horth]
    refine integral_congr_ae ?_
    filter_upwards [lcaFourierIsometry_cc_ae μG (translateCC g f)] with χ hχ
    change (χ g : ℂ) * (star (PontryaginDual.l1FourierTransform μG f χ) * ψ χ) =
      ⟪(lcaFourierIsometry μG ((memLp_cc μG (translateCC g f)).toLp (translateCC g f))) χ, ψ χ⟫_ℂ
    rw [RCLike.inner_apply', hχ]
    have htr : PontryaginDual.l1FourierTransform μG (translateCC g f) χ =
        star (χ g : ℂ) * PontryaginDual.l1FourierTransform μG f χ := by
      change PontryaginDual.l1FourierTransform μG (fun x ↦ f (g⁻¹ * x)) χ = _
      rw [PontryaginDual.l1FourierTransform_mul_left, map_inv, Circle.coe_inv_eq_conj,
        RCLike.star_def]
    rw [htr, RCLike.star_def, map_mul, starRingEnd_self_apply]
    ring
  have hcompact_zero (K : Set (PontryaginDual G)) (hK : IsCompact K) :
      ∀ᵐ χ ∂μDual, χ ∈ K → ψ χ = 0 := by
    obtain ⟨n, f, hf_pos⟩ :=
      PontryaginDual.exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μG hK
    have hae : ∀ᵐ χ ∂μDual, ∀ i : Fin n,
        star (PontryaginDual.l1FourierTransform μG (f i) χ) * ψ χ = 0 :=
      ae_all_iff.mpr fun i ↦ hmul_zero (f i)
    filter_upwards [hae] with χ hχ hχK
    by_contra hψ_ne
    have hzero (i : Fin n) : ‖PontryaginDual.l1FourierTransform μG (f i) χ‖ ^ 2 = 0 := by
      have hi := mul_eq_zero.mp (hχ i)
      rcases hi with h1 | h2
      · rw [star_eq_zero] at h1
        rw [h1, norm_zero, sq, mul_zero]
      · exact (hψ_ne h2).elim
    have hsum_zero : ∑ i : Fin n, ‖PontryaginDual.l1FourierTransform μG (f i) χ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hzero i
    exact (hf_pos χ hχK).ne' hsum_zero
  have hsq_int : Integrable (fun χ ↦ ‖ψ χ‖ ^ 2) μDual :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  have hsq_zero : (fun χ ↦ ‖ψ χ‖ ^ 2) =ᵐ[μDual] 0 := by
    refine hsq_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
      fun k _ hk_supp ↦ ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hcompact_zero (tsupport k) hk_supp] with χ hχ
    by_cases hmem : χ ∈ tsupport k
    · simp [hχ hmem]
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hsq_zero] with χ hχ
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hχ)

/-- The Plancherel linear isometry `lcaFourierIsometry μG` is surjective. -/
theorem lcaFourierIsometry_surjective :
    Function.Surjective (lcaFourierIsometry μG) := by
  let K : Submodule ℂ (Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)) :=
    LinearMap.range (lcaFourierIsometry μG).toLinearMap
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ψ hψ
    refine eq_zero_of_forall_inner_lcaFourierIsometry_eq_zero μG ψ fun u ↦ ?_
    exact (Submodule.mem_orthogonal K ψ).mp hψ _ ⟨u, rfl⟩
  have hK_clos : K.topologicalClosure = ⊤ := by
    rw [← K.orthogonal_orthogonal_eq_closure, hK_orth, Submodule.bot_orthogonal_eq_top]
  have hK_closed : IsClosed (K : Set (Lp ℂ 2 (PontryaginDual.plancherelMeasure μG))) :=
    (lcaFourierIsometry μG).isometry.isUniformInducing.isComplete_range.isClosed
  have hK_top : K = ⊤ := by
    rw [← hK_closed.submodule_topologicalClosure_eq, hK_clos]
  intro ψ
  have hmem : ψ ∈ K := hK_top.symm ▸ Submodule.mem_top
  exact hmem

/-- **Unitary Plancherel Equivalence**: the surjective `ℂ`-linear isometric isomorphism
`Lp ℂ 2 μG ≃ₗᵢ[ℂ] Lp ℂ 2 (PontryaginDual.plancherelMeasure μG)` extending
`PontryaginDual.l1FourierTransform μG` on `C_c(G, ℂ)`. -/
def lcaFourierEquiv :
    Lp ℂ 2 μG ≃ₗᵢ[ℂ] Lp ℂ 2 (PontryaginDual.plancherelMeasure μG) :=
  LinearIsometryEquiv.ofSurjective (lcaFourierIsometry μG) (lcaFourierIsometry_surjective μG)

/-- On every compactly supported continuous function `f : C_c(G, ℂ)`, `lcaFourierEquiv μG` agrees
almost everywhere with `PontryaginDual.l1FourierTransform μG f`. -/
theorem lcaFourierEquiv_cc_ae (f : C_c(G, ℂ)) :
    (lcaFourierEquiv μG ((f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f) :
      PontryaginDual G → ℂ) =ᵐ[PontryaginDual.plancherelMeasure μG]
    PontryaginDual.l1FourierTransform μG f :=
  lcaFourierIsometry_cc_ae μG f

/-- The pair `(μG, PontryaginDual.plancherelMeasure μG)` satisfies
`MeasureTheory.IsPlancherelMeasure`. -/
theorem isPlancherelMeasure_plancherelMeasure :
    MeasureTheory.IsPlancherelMeasure μG (PontryaginDual.plancherelMeasure μG) :=
  ⟨lcaFourierEquiv μG, lcaFourierEquiv_cc_ae μG⟩

/-! ### Section 2: Agreement on $L^1(G) \cap L^2(G)$ and Character Modulation -/

/-- Pairing identity extending `MeasureTheory.integral_conj_mul_lcaInvFourierTransform` from
`h ∈ C_c(G, ℂ)` to all `g ∈ L^1(G, μG)` by density of `C_c(G, ℂ)` in `L^1(G, μG)`. -/
theorem integral_conj_mul_lcaInvFourierTransform_of_integrable
    {g : G → ℂ} (hg : Integrable g μG)
    {φ : PontryaginDual G → ℂ} (hφ : Integrable φ (PontryaginDual.plancherelMeasure μG)) :
    ∫ y, star (g y) *
        MeasureTheory.lcaInvFourierTransform (PontryaginDual.plancherelMeasure μG) φ y ∂μG =
      ∫ ξ, star (PontryaginDual.l1FourierTransform μG g ξ) * φ ξ
        ∂(PontryaginDual.plancherelMeasure μG) := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let C : ℝ := ∫ ξ, ‖φ ξ‖ ∂μDual
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  have hinv_cont : Continuous (MeasureTheory.lcaInvFourierTransform μDual φ) :=
    MeasureTheory.continuous_lcaInvFourierTransform μDual hφ
  have hinv_le (y : G) : ‖MeasureTheory.lcaInvFourierTransform μDual φ y‖ ≤ C :=
    MeasureTheory.norm_lcaInvFourierTransform_le μDual y
  have hL_int {u : G → ℂ} (hu : Integrable u μG) :
      Integrable (fun y ↦ star (u y) * MeasureTheory.lcaInvFourierTransform μDual φ y) μG :=
    (hu.norm.mul_const C).mono'
      ((Complex.conjCLE.toContinuousLinearMap.integrable_comp hu).aestronglyMeasurable.mul
        hinv_cont.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (hinv_le y) (norm_nonneg _))
  have hR_int {u : G → ℂ} (hu : Integrable u μG) :
      Integrable (fun ξ ↦ star (PontryaginDual.l1FourierTransform μG u ξ) * φ ξ) μDual :=
    (hφ.norm.const_mul (∫ y, ‖u y‖ ∂μG)).mono'
      ((continuous_star.comp
        (PontryaginDual.continuous_l1FourierTransform hu)).aestronglyMeasurable.mul
        hφ.aestronglyMeasurable)
      (.of_forall fun ξ ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right
          (PontryaginDual.norm_l1FourierTransform_le μG u ξ) (norm_nonneg _))
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * (C + 1))
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hdense : Dense {v : Lp ℂ 1 μG |
      ∃ h : G → ℂ, Continuous h ∧ HasCompactSupport h ∧ v =ᵐ[μG] h} :=
    Lp.dense_setOf_continuous_hasCompactSupport ENNReal.one_ne_top
  obtain ⟨v, hv_dist, h, hh_cont, hh_supp, hvh⟩ :=
    Metric.dense_iff.mp hdense ((memLp_one_iff_integrable.mpr hg).toLp g) δ hδ_pos
  have hh_int : Integrable h μG := hh_cont.integrable_of_hasCompactSupport hh_supp
  have hL1_diff : ∫ y, ‖g y - h y‖ ∂μG < δ := by
    have hnorm_eq : ∫ y, ‖g y - h y‖ ∂μG = dist v ((memLp_one_iff_integrable.mpr hg).toLp g) := by
      rw [dist_comm, dist_eq_norm, Lp.norm_def,
        eLpNorm_one_eq_lintegral_eNorm
          (Lp.aestronglyMeasurable ((memLp_one_iff_integrable.mpr hg).toLp g - v)),
        ← integral_norm_eq_lintegral_eNorm
          (Lp.aestronglyMeasurable ((memLp_one_iff_integrable.mpr hg).toLp g - v))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((memLp_one_iff_integrable.mpr hg).toLp g) v,
        (memLp_one_iff_integrable.mpr hg).coeFn_toLp, hvh] with y hsub hg_ae hv_ae
      rw [hsub, Pi.sub_apply, hg_ae, hv_ae]
    exact hnorm_eq.trans_lt hv_dist
  have hL_err :
      ‖(∫ y, star (g y) * MeasureTheory.lcaInvFourierTransform μDual φ y ∂μG) -
        ∫ y, star (h y) * MeasureTheory.lcaInvFourierTransform μDual φ y ∂μG‖ ≤ C * δ := by
    rw [← integral_sub (hL_int hg) (hL_int hh_int)]
    refine (norm_integral_le_of_norm_le ((hg.sub hh_int).norm.mul_const C)
      (.of_forall fun y ↦ ?_)).trans ?_
    · change ‖star (g y) * _ - star (h y) * _‖ ≤ ‖g y - h y‖ * C
      rw [← sub_mul, ← star_sub, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hinv_le y) (norm_nonneg _)
    · rw [integral_mul_const, mul_comm]
      exact mul_le_mul_of_nonneg_left hL1_diff.le hC_nonneg
  have hR_err :
      ‖(∫ ξ, star (PontryaginDual.l1FourierTransform μG g ξ) * φ ξ ∂μDual) -
        ∫ ξ, star (PontryaginDual.l1FourierTransform μG h ξ) * φ ξ ∂μDual‖ ≤ C * δ := by
    rw [← integral_sub (hR_int hg) (hR_int hh_int)]
    refine (norm_integral_le_of_norm_le (hφ.norm.const_mul δ)
      (.of_forall fun ξ ↦ ?_)).trans ?_
    · change ‖star (PontryaginDual.l1FourierTransform μG g ξ) * φ ξ -
        star (PontryaginDual.l1FourierTransform μG h ξ) * φ ξ‖ ≤ δ * ‖φ ξ‖
      rw [← sub_mul, ← star_sub, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right
        ((PontryaginDual.norm_l1FourierTransform_sub_le hg hh_int ξ).trans hL1_diff.le)
        (norm_nonneg _)
    · rw [integral_const_mul, mul_comm]
  have hcc :=
    MeasureTheory.IsPlancherelMeasure.integral_conj_mul_lcaInvFourierTransform
      (μG := μG) (μDual := μDual) hh_cont hh_supp hφ
  rw [dist_eq_norm]
  change ‖(∫ y, star (g y) * MeasureTheory.lcaInvFourierTransform μDual φ y ∂μG) -
          ∫ ξ, star (PontryaginDual.l1FourierTransform μG g ξ) * φ ξ ∂μDual‖ ≤ ε
  calc ‖(∫ y, star (g y) * MeasureTheory.lcaInvFourierTransform μDual φ y ∂μG) -
          ∫ ξ, star (PontryaginDual.l1FourierTransform μG g ξ) * φ ξ ∂μDual‖
      = ‖((∫ y, star (g y) * MeasureTheory.lcaInvFourierTransform μDual φ y ∂μG) -
            ∫ y, star (h y) * MeasureTheory.lcaInvFourierTransform μDual φ y ∂μG) -
          ((∫ ξ, star (PontryaginDual.l1FourierTransform μG g ξ) * φ ξ ∂μDual) -
            ∫ ξ, star (PontryaginDual.l1FourierTransform μG h ξ) * φ ξ ∂μDual)‖ := by
        rw [hcc]; congr 1; ring
    _ ≤ C * δ + C * δ := (norm_sub_le _ _).trans (add_le_add hL_err hR_err)
    _ ≤ (C + 1) * δ + (C + 1) * δ := by
        have : C * δ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
        linarith
    _ = ε := by dsimp [δ]; field_simp [show (C + 1 : ℝ) ≠ 0 by linarith]; ring

/-- If `Ψ : Lp ℂ 2 (plancherelMeasure μG)` and a continuous function `F : PontryaginDual G → ℂ`
agree almost everywhere on every compact subset of `PontryaginDual G`, then they agree almost
everywhere on `PontryaginDual G`. -/
private lemma ae_eq_continuous_of_forall_isCompact_ae_eq
    (Ψ : Lp ℂ 2 (PontryaginDual.plancherelMeasure μG))
    {F : PontryaginDual G → ℂ} (hF_cont : Continuous F)
    (hK_ae : ∀ K : Set (PontryaginDual G), IsCompact K →
      ∀ᵐ ξ ∂(PontryaginDual.plancherelMeasure μG), ξ ∈ K → Ψ ξ = F ξ) :
    (Ψ : PontryaginDual G → ℂ) =ᵐ[PontryaginDual.plancherelMeasure μG] F := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let Ψ₀ : PontryaginDual G → ℂ := (Lp.aestronglyMeasurable Ψ).mk Ψ
  have hΨ₀_meas : Measurable Ψ₀ := (Lp.aestronglyMeasurable Ψ).stronglyMeasurable_mk.measurable
  have hΨ₀_ae : (Ψ : PontryaginDual G → ℂ) =ᵐ[μDual] Ψ₀ := (Lp.aestronglyMeasurable Ψ).ae_eq_mk
  have hK_ae₀ (K : Set (PontryaginDual G)) (hK : IsCompact K) :
      ∀ᵐ ξ ∂μDual, ξ ∈ K → Ψ₀ ξ = F ξ := by
    filter_upwards [hK_ae K hK, hΨ₀_ae] with ξ h1 h2 hξK
    exact h2.symm.trans (h1 hξK)
  let S : Set (PontryaginDual G) := {ξ | Ψ₀ ξ ≠ F ξ}
  have hS_meas : MeasurableSet S := (measurableSet_eq_fun hΨ₀_meas hF_cont.measurable).compl
  have hS_fin_zero {A : Set (PontryaginDual G)} (hA_sub : A ⊆ S) (hA_meas : MeasurableSet A)
      (hA_fin : μDual A ≠ ∞) : μDual A = 0 := by
    rw [hA_meas.measure_eq_iSup_isCompact_of_ne_top hA_fin]
    simp only [ENNReal.iSup_eq_zero]
    intro K hKA hK
    have hae : ∀ᵐ ξ ∂μDual, ξ ∉ K := by
      filter_upwards [hK_ae₀ K hK] with ξ hξ hξK
      exact hA_sub (hKA hξK) (hξ hξK)
    simpa [ae_iff] using hae
  have hP_fin (n : ℕ) : μDual {ξ | 1 / ((n : ℝ) + 1) ≤ ‖Ψ₀ ξ‖} ≠ ∞ := by
    set c : ℝ := 1 / ((n : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    have hΨ₀_mem : MemLp Ψ₀ 2 μDual := (Lp.memLp Ψ).ae_eq hΨ₀_ae
    have hsq_int : Integrable (fun ξ ↦ ‖Ψ₀ ξ‖ ^ 2) μDual :=
      (memLp_two_iff_integrable_sq_norm hΨ₀_meas.aestronglyMeasurable).mp hΨ₀_mem
    have hle := mul_meas_ge_le_lintegral₀ (μ := μDual)
      (hΨ₀_meas.eNorm.pow_const 2).aemeasurable (ENNReal.ofReal (c ^ 2))
    have hsub : {ξ | c ≤ ‖Ψ₀ ξ‖} ⊆ {ξ | ENNReal.ofReal (c ^ 2) ≤ ‖Ψ₀ ξ‖ₑ ^ 2} := fun ξ hξ ↦ by
      have hsq : c ^ 2 ≤ ‖Ψ₀ ξ‖ ^ 2 := by nlinarith [ (show c ≤ ‖Ψ₀ ξ‖ from hξ) ]
      change ENNReal.ofReal (c ^ 2) ≤ ‖Ψ₀ ξ‖ₑ ^ 2
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hsq
    have hlin_lt : ∫⁻ ξ, ‖Ψ₀ ξ‖ₑ ^ 2 ∂μDual < ∞ := by
      refine (le_of_eq ?_).trans_lt hsq_int.hasFiniteIntegral
      refine lintegral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _)]
    have hmul_lt : ENNReal.ofReal (c ^ 2) * μDual {ξ | c ≤ ‖Ψ₀ ξ‖} < ∞ :=
      (mul_le_mul_right (measure_mono hsub) _).trans_lt (hle.trans_lt hlin_lt)
    have hc2_ne : ENNReal.ofReal (c ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc_pos)).ne'
    intro htop
    rw [htop, ENNReal.mul_top hc2_ne] at hmul_lt
    exact lt_irrefl ∞ hmul_lt
  have hU_fin (n : ℕ) : μDual {ξ | 1 / ((n : ℝ) + 1) < ‖F ξ‖} ≠ ∞ := by
    set c : ℝ := 1 / ((n : ℝ) + 1)
    have hU_open : IsOpen {ξ | c < ‖F ξ‖} := isOpen_lt continuous_const hF_cont.norm
    have hle : μDual {ξ | c < ‖F ξ‖} ≤ μDual {ξ | c ≤ ‖Ψ₀ ξ‖} := by
      rw [hU_open.measure_eq_iSup_isCompact]
      refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ measure_mono_ae ?_
      filter_upwards [hK_ae₀ K hK] with ξ hξ hξK
      rw [hξ hξK]
      exact (hKU hξK).le
    exact ne_top_of_le_ne_top (hP_fin n) hle
  have hP_zero (n : ℕ) : μDual ({ξ | 1 / ((n : ℝ) + 1) ≤ ‖Ψ₀ ξ‖} ∩ S) = 0 :=
    hS_fin_zero inter_subset_right
      ((measurableSet_le measurable_const hΨ₀_meas.norm).inter hS_meas)
      (ne_top_of_le_ne_top (hP_fin n) (measure_mono inter_subset_left))
  have hU_zero (n : ℕ) : μDual ({ξ | 1 / ((n : ℝ) + 1) < ‖F ξ‖} ∩ S) = 0 :=
    hS_fin_zero inter_subset_right
      ((isOpen_lt continuous_const hF_cont.norm).measurableSet.inter hS_meas)
      (ne_top_of_le_ne_top (hU_fin n) (measure_mono inter_subset_left))
  have hcover : S ⊆
      (⋃ n : ℕ, {ξ | 1 / ((n : ℝ) + 1) ≤ ‖Ψ₀ ξ‖} ∩ S) ∪
      (⋃ n : ℕ, {ξ | 1 / ((n : ℝ) + 1) < ‖F ξ‖} ∩ S) := fun ξ hξ ↦ by
    by_cases hΨ0 : Ψ₀ ξ = 0
    · have hF0 : F ξ ≠ 0 := fun h0 ↦ hξ (hΨ0.trans h0.symm)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hF0)
      exact Or.inr (mem_iUnion.mpr ⟨n, hn, hξ⟩)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hΨ0)
      exact Or.inl (mem_iUnion.mpr ⟨n, hn.le, hξ⟩)
  have hS_zero : μDual S = 0 :=
    measure_mono_null hcover
      (measure_union_null (measure_iUnion_null hP_zero) (measure_iUnion_null hU_zero))
  have hΨ₀_F : Ψ₀ =ᵐ[μDual] F := ae_iff.mpr hS_zero
  exact hΨ₀_ae.trans hΨ₀_F

/-- **Agreement of `lcaFourierEquiv μG` with `l1FourierTransform μG` on $L^1(G) \cap L^2(G)$**:
for every `f : G → ℂ` with `Integrable f μG` and `MemLp f 2 μG`, `lcaFourierEquiv μG (hf₂.toLp f)`
agrees almost everywhere with `PontryaginDual.l1FourierTransform μG f`. -/
theorem lcaFourierEquiv_toLp_ae {f : G → ℂ} (hf₁ : Integrable f μG) (hf₂ : MemLp f 2 μG) :
    (lcaFourierEquiv μG (hf₂.toLp f) : PontryaginDual G → ℂ) =ᵐ[PontryaginDual.plancherelMeasure μG]
      PontryaginDual.l1FourierTransform μG f := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let Ψ : Lp ℂ 2 μDual := lcaFourierEquiv μG (hf₂.toLp f)
  let F : PontryaginDual G → ℂ := PontryaginDual.l1FourierTransform μG f
  have hF_cont : Continuous F := PontryaginDual.continuous_l1FourierTransform hf₁
  have hPl : MeasureTheory.IsPlancherelMeasure μG μDual :=
    isPlancherelMeasure_plancherelMeasure μG
  have hPl_eq : hPl.fourierEquiv = lcaFourierEquiv μG :=
    (hPl.fourierEquiv_unique (lcaFourierEquiv μG) (lcaFourierEquiv_cc_ae μG)).symm
  refine ae_eq_continuous_of_forall_isCompact_ae_eq μG Ψ hF_cont fun K hK ↦ ?_
  obtain ⟨η, hη_one, -, hη_supp, -⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  have hηΨ_int : Integrable (fun ξ ↦ (η ξ : ℂ) * Ψ ξ) μDual := by
    have hη_mem : MemLp (fun ξ ↦ (η ξ : ℂ)) 2 μDual :=
      (Complex.continuous_ofReal.comp η.continuous).memLp_of_hasCompactSupport
        (hη_supp.comp_left Complex.ofReal_zero)
    exact hη_mem.integrable_mul (Lp.memLp Ψ)
  have hηF_int : Integrable (fun ξ ↦ (η ξ : ℂ) * F ξ) μDual :=
    ((Complex.continuous_ofReal.comp η.continuous).mul hF_cont).integrable_of_hasCompactSupport
      ((hη_supp.comp_left Complex.ofReal_zero).mul_right)
  have hdiff_int : Integrable (fun ξ ↦ (η ξ : ℂ) * (Ψ ξ - F ξ)) μDual :=
    (hηΨ_int.sub hηF_int).congr (.of_forall fun ξ ↦ (mul_sub _ _ _).symm)
  have hdiff_zero : (fun ξ ↦ (η ξ : ℂ) * (Ψ ξ - F ξ)) =ᵐ[μDual] 0 := by
    refine hdiff_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
      fun k hk_cont hk_supp ↦ ?_
    let φ : PontryaginDual G → ℂ := fun ξ ↦ (k ξ : ℂ) * (η ξ : ℂ)
    have hφ_cont : Continuous φ :=
      (Complex.continuous_ofReal.comp hk_cont).mul (Complex.continuous_ofReal.comp η.continuous)
    have hφ_supp : HasCompactSupport φ := (hk_supp.comp_left Complex.ofReal_zero).mul_right
    have hφ₁ : Integrable φ μDual := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    have hφ₂ : MemLp φ 2 μDual := hφ_cont.memLp_of_hasCompactSupport hφ_supp
    let uφ : Lp ℂ 2 μG := hPl.fourierEquiv.symm (hφ₂.toLp φ)
    have huφ_hat_ae : (hPl.fourierEquiv uφ : PontryaginDual G → ℂ) =ᵐ[μDual] φ := by
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hφ₂.coeFn_toLp
    have huφ_int : Integrable (hPl.fourierEquiv uφ) μDual := hφ₁.congr huφ_hat_ae.symm
    have hinv_ae : MeasureTheory.lcaInvFourierTransform μDual φ =ᵐ[μG] uφ := by
      have h1 := hPl.invFourierC0_ae_eq_of_mem_l2 uφ huφ_int
      have h2 : ∀ y : G,
          hPl.invFourierC0 ((memLp_one_iff_integrable.mpr huφ_int).toLp (hPl.fourierEquiv uφ)) y =
            MeasureTheory.lcaInvFourierTransform μDual φ y := fun y ↦ by
        change MeasureTheory.lcaInvFourierTransform μDual _ y = _
        exact MeasureTheory.lcaInvFourierTransform_congr_ae μDual
          ((memLp_one_iff_integrable.mpr huφ_int).coeFn_toLp.trans huφ_hat_ae) y
      exact h1.mono fun y hy ↦ (h2 y).symm.trans hy
    have hpair := integral_conj_mul_lcaInvFourierTransform_of_integrable μG hf₁ hφ₁
    have hLHS : ∫ y, star (f y) * MeasureTheory.lcaInvFourierTransform μDual φ y ∂μG =
        ∫ ξ, star (Ψ ξ) * φ ξ ∂μDual := by
      have h1 : ∫ y, star (f y) * MeasureTheory.lcaInvFourierTransform μDual φ y ∂μG =
          ⟪hf₂.toLp f, uφ⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf₂.coeFn_toLp, hinv_ae] with y hy₁ hy₂
        rw [RCLike.inner_apply', RCLike.star_def, hy₁, hy₂]
      have h2 : ⟪hf₂.toLp f, uφ⟫_ℂ = ⟪Ψ, hφ₂.toLp φ⟫_ℂ := by
        have h3 := hPl.fourierEquiv.inner_map_map (hf₂.toLp f) uφ
        rw [LinearIsometryEquiv.apply_symm_apply, hPl_eq] at h3
        exact h3.symm
      have h4 : ⟪Ψ, hφ₂.toLp φ⟫_ℂ = ∫ ξ, star (Ψ ξ) * φ ξ ∂μDual := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφ₂.coeFn_toLp] with ξ hξ
        rw [RCLike.inner_apply', RCLike.star_def, hξ]
      exact h1.trans (h2.trans h4)
    rw [hLHS] at hpair
    have hpair_star := congrArg star hpair
    rw [RCLike.star_def, ← integral_conj, ← integral_conj] at hpair_star
    have hint_Ψ : Integrable (fun ξ ↦ φ ξ * Ψ ξ) μDual := hφ₂.integrable_mul (Lp.memLp Ψ)
    have hint_F : Integrable (fun ξ ↦ φ ξ * F ξ) μDual :=
      (hφ_cont.mul hF_cont).integrable_of_hasCompactSupport (hφ_supp.mul_right)
    have hΨ_eq_F : ∫ ξ, φ ξ * Ψ ξ ∂μDual = ∫ ξ, φ ξ * F ξ ∂μDual := by
      have hL' : ∫ ξ, (starRingEnd ℂ) (star (Ψ ξ) * φ ξ) ∂μDual = ∫ ξ, φ ξ * Ψ ξ ∂μDual :=
        integral_congr_ae (.of_forall fun ξ ↦ by
          dsimp [φ]
          rw [map_mul, starRingEnd_self_apply, map_mul,
            Complex.conj_ofReal, Complex.conj_ofReal, mul_comm])
      have hR' : ∫ ξ, (starRingEnd ℂ) (star (F ξ) * φ ξ) ∂μDual = ∫ ξ, φ ξ * F ξ ∂μDual :=
        integral_congr_ae (.of_forall fun ξ ↦ by
          dsimp [φ]
          rw [map_mul, starRingEnd_self_apply, map_mul,
            Complex.conj_ofReal, Complex.conj_ofReal, mul_comm])
      exact hL'.symm.trans (hpair_star.trans hR')
    have hrew : ∫ ξ, k ξ • ((η ξ : ℂ) * (Ψ ξ - F ξ)) ∂μDual =
        ∫ ξ, (φ ξ * Ψ ξ - φ ξ * F ξ) ∂μDual :=
      integral_congr_ae (.of_forall fun ξ ↦ by
        change (k ξ : ℂ) * ((η ξ : ℂ) * (Ψ ξ - F ξ)) =
          ((k ξ : ℂ) * (η ξ : ℂ)) * Ψ ξ - ((k ξ : ℂ) * (η ξ : ℂ)) * F ξ
        ring)
    rw [hrew, integral_sub hint_Ψ hint_F, hΨ_eq_F, sub_self]
  filter_upwards [hdiff_zero] with ξ hξ hξK
  change (η ξ : ℂ) * (Ψ ξ - F ξ) = 0 at hξ
  rw [hη_one hξK, Pi.one_apply, Complex.ofReal_one, one_mul, sub_eq_zero] at hξ
  exact hξ

/-- For every `f ∈ L^1(G, μG) ∩ L^2(G, μG)`, its $L^1$ Fourier transform belongs to
`L^2(PontryaginDual G, plancherelMeasure μG)`. -/
theorem memLp_two_l1FourierTransform {f : G → ℂ} (hf₁ : Integrable f μG) (hf₂ : MemLp f 2 μG) :
    MemLp (PontryaginDual.l1FourierTransform μG f) 2 (PontryaginDual.plancherelMeasure μG) :=
  (Lp.memLp (lcaFourierEquiv μG (hf₂.toLp f))).ae_eq (lcaFourierEquiv_toLp_ae μG hf₁ hf₂)

/-- **Plancherel Identity on $L^1(G) \cap L^2(G)$**: for every `f : G → ℂ` with `Integrable f μG`
and `MemLp f 2 μG`, `∫ ξ, ‖f̂(ξ)‖² ∂(plancherelMeasure μG) = ‖hf₂.toLp f‖²`. -/
theorem integral_norm_sq_l1FourierTransform_of_memLp
    {f : G → ℂ} (hf₁ : Integrable f μG) (hf₂ : MemLp f 2 μG) :
    ∫ ξ, ‖PontryaginDual.l1FourierTransform μG f ξ‖ ^ 2 ∂(PontryaginDual.plancherelMeasure μG) =
      ‖hf₂.toLp f‖ ^ 2 := by
  have hmem := memLp_two_l1FourierTransform μG hf₁ hf₂
  rw [← norm_sq_toLp_eq_integral hmem]
  have heq : hmem.toLp (PontryaginDual.l1FourierTransform μG f) =
      lcaFourierEquiv μG (hf₂.toLp f) := by
    apply Lp.ext
    exact hmem.coeFn_toLp.trans (lcaFourierEquiv_toLp_ae μG hf₁ hf₂).symm
  rw [heq, LinearIsometryEquiv.norm_map]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
/-- Multiplying an `L^2(G, μG)` function by a character `ξ₀ : PontryaginDual G` preserves
`MemLp`. -/
lemma memLp_char_mul (ξ₀ : PontryaginDual G) (u : Lp ℂ 2 μG) :
    MemLp (fun x ↦ (ξ₀ x : ℂ) * u x) 2 μG := by
  refine (Lp.memLp u).mono
    ((continuous_subtype_val.comp (map_continuous ξ₀)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u))
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, Circle.norm_coe, one_mul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
/-- Character modulation on `Lp ℂ 2 μG`: multiplying `u : Lp ℂ 2 μG` pointwise by
`x ↦ (ξ₀ x : ℂ)`. -/
def charMulLp (ξ₀ : PontryaginDual G) (u : Lp ℂ 2 μG) : Lp ℂ 2 μG :=
  (memLp_char_mul μG ξ₀ u).toLp (fun x ↦ (ξ₀ x : ℂ) * u x)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
/-- Almost-everywhere evaluation of `charMulLp μG ξ₀ u`. -/
theorem coeFn_charMulLp (ξ₀ : PontryaginDual G) (u : Lp ℂ 2 μG) :
    (charMulLp μG ξ₀ u : G → ℂ) =ᵐ[μG] fun x ↦ (ξ₀ x : ℂ) * u x :=
  (memLp_char_mul μG ξ₀ u).coeFn_toLp

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
/-- Character modulation preserves the `L^2` norm. -/
@[simp]
theorem norm_charMulLp (ξ₀ : PontryaginDual G) (u : Lp ℂ 2 μG) :
    ‖charMulLp μG ξ₀ u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (charMulLp μG ξ₀ u))
    (Lp.aestronglyMeasurable u) ?_
  filter_upwards [coeFn_charMulLp μG ξ₀ u] with x hx
  rw [hx, norm_mul, Circle.norm_coe, one_mul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] [μG.IsHaarMeasure]
  [μG.Regular] in
private lemma continuous_charMulLp (ξ₀ : PontryaginDual G) :
    Continuous (charMulLp μG ξ₀) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun u v ↦ ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : charMulLp μG ξ₀ u - charMulLp μG ξ₀ v = charMulLp μG ξ₀ (u - v) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (charMulLp μG ξ₀ u) (charMulLp μG ξ₀ v),
      coeFn_charMulLp μG ξ₀ u, coeFn_charMulLp μG ξ₀ v,
      coeFn_charMulLp μG ξ₀ (u - v), Lp.coeFn_sub u v] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply, mul_sub]
  rw [hsub, norm_charMulLp]

/-- **Character Modulation Property of `lcaFourierEquiv μG`**: modulating `u ∈ L^2(G)` by a
character `ξ₀` shifts its Plancherel Fourier transform by
`ξ ↦ (lcaFourierEquiv μG u) (ξ₀⁻¹ * ξ)`. -/
theorem lcaFourierEquiv_charMulLp_ae (ξ₀ : PontryaginDual G) (u : Lp ℂ 2 μG) :
    (lcaFourierEquiv μG (charMulLp μG ξ₀ u) : PontryaginDual G → ℂ)
      =ᵐ[PontryaginDual.plancherelMeasure μG]
    fun ξ ↦ (lcaFourierEquiv μG u : PontryaginDual G → ℂ) (ξ₀⁻¹ * ξ) := by
  let μDual := PontryaginDual.plancherelMeasure μG
  have heq : lcaFourierEquiv μG (charMulLp μG ξ₀ u) =
      MeasureTheory.Lp.leftTranslation μDual 2 ℂ ξ₀ (lcaFourierEquiv μG u) := by
    have hdense : Dense {v : Lp ℂ 2 μG |
        ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ v =ᵐ[μG] f} :=
      Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)
    refine congrFun (Continuous.ext_on hdense
      ((lcaFourierEquiv μG).continuous.comp (continuous_charMulLp μG ξ₀))
      ((MeasureTheory.Lp.leftTranslation μDual 2 ℂ ξ₀).continuous.comp
        (lcaFourierEquiv μG).continuous) ?_) u
    rintro v ⟨f, hfc, hfs, hvf⟩
    let fc : C_c(G, ℂ) := ⟨⟨f, hfc⟩, hfs⟩
    let ξfc : C_c(G, ℂ) :=
      ⟨⟨fun x ↦ (ξ₀ x : ℂ) * f x,
        (continuous_subtype_val.comp (map_continuous ξ₀)).mul hfc⟩, hfs.mul_left⟩
    have hv_eq : v = ccToLp μG fc :=
      Lp.ext (hvf.trans (memLp_cc μG fc).coeFn_toLp.symm)
    have hchar_eq : charMulLp μG ξ₀ v = ccToLp μG ξfc := by
      rw [hv_eq]
      apply Lp.ext
      filter_upwards [coeFn_charMulLp μG ξ₀ (ccToLp μG fc),
        (memLp_cc μG fc).coeFn_toLp, (memLp_cc μG ξfc).coeFn_toLp] with x h1 h2 h3
      change (charMulLp μG ξ₀ (ccToLp μG fc) : G → ℂ) x = ((memLp_cc μG ξfc).toLp ξfc : G → ℂ) x
      rw [h1, h3]
      change (ξ₀ x : ℂ) * ((memLp_cc μG fc).toLp fc : G → ℂ) x = (ξ₀ x : ℂ) * f x
      rw [h2]; rfl
    change lcaFourierEquiv μG (charMulLp μG ξ₀ v) =
      MeasureTheory.Lp.leftTranslation μDual 2 ℂ ξ₀ (lcaFourierEquiv μG v)
    rw [hchar_eq, hv_eq]
    apply Lp.ext
    filter_upwards [lcaFourierEquiv_cc_ae μG ξfc,
      MeasureTheory.Lp.coeFn_leftTranslation (𝕜 := ℂ) ξ₀ (lcaFourierEquiv μG (ccToLp μG fc)),
      (measurePreserving_mul_left μDual ξ₀⁻¹).quasiMeasurePreserving.ae
        (lcaFourierEquiv_cc_ae μG fc)] with ξ h1 h2 h3
    change (lcaFourierEquiv μG ((memLp_cc μG ξfc).toLp ξfc) : PontryaginDual G → ℂ) ξ =
      (MeasureTheory.Lp.leftTranslation μDual 2 ℂ ξ₀ (lcaFourierEquiv μG (ccToLp μG fc)) :
        PontryaginDual G → ℂ) ξ
    rw [h1, h2]
    change PontryaginDual.l1FourierTransform μG ξfc ξ =
      (lcaFourierEquiv μG ((memLp_cc μG fc).toLp fc) : PontryaginDual G → ℂ) (ξ₀⁻¹ * ξ)
    rw [h3]
    simp only [PontryaginDual.l1FourierTransform_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change ((ξ₀ x : ℂ) * f x) * star (ξ x : ℂ) = f x * star ((ξ₀⁻¹ * ξ) x : ℂ)
    have hc : star ((ξ₀⁻¹ * ξ) x : ℂ) = (ξ₀ x : ℂ) * star (ξ x : ℂ) := by
      have hmul : ((ξ₀⁻¹ * ξ) x : ℂ) = (ξ₀ x⁻¹ : ℂ) * (ξ x : ℂ) := by
        rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, ← map_inv, Circle.coe_mul]
      have hc0 : star (ξ₀ x⁻¹ : ℂ) = (ξ₀ x : ℂ) := by
        rw [map_inv, Circle.coe_inv_eq_conj, RCLike.star_def, RCLike.conj_conj]
      rw [hmul, star_mul', hc0]
    rw [hc]
    ring
  rw [heq]
  exact MeasureTheory.Lp.coeFn_leftTranslation (𝕜 := ℂ) ξ₀ (lcaFourierEquiv μG u)

end PlancherelEquiv

end Papers.arxiv_2502_15004
