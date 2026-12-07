module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Papers.arxiv_2511_21466.OptimalTransportCBO
public import Papers.arxiv_2511_21466.WassersteinOverWasserstein
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Mean-Field OT-CBO Pushforward Map $\Psi_{\Delta t}$ and One-Step Variance Contraction

This module formalizes the one-step variance contraction for Proposition 3
(`\label{prop:consensus}`) and the canonical mean-field update map $\Psi_{\Delta t}$ on
$\mathcal{P}_2(E)$ from Section 5.2 of De Deyn, Herty, and Samaey (`arXiv:2511.21466v3`) under
standard Lean axioms:

1. **Proposition 3 (`\label{prop:consensus}`, one-step forms)**: pushforward second-moment
   preservation (`hasFiniteMoment_map_of_ae_dist_eq`), `wowMapOfFiniteMoment`, exact
   change-of-variables `populationFrechetEnergy_map_eq`, one-step variance inequalities
   `otMeanFieldVariance_map_le` / `otMeanFieldMinVariance_map_le`, and specialization to
   `otCboUpdate` along Kantorovich optimal transport maps
   (`otMeanFieldVariance_map_le_of_otCboUpdate`).
2. **Canonical geodesic map $\Psi_{\Delta t}$**: `canonicalOtMeanFieldMap`, constant-speed
   contraction `dist_canonicalOtMeanFieldMap_target`, agreement with `otCboUpdate` on
   absolutely continuous laws (`canonicalOtMeanFieldMap_eq_otCboUpdate_of_ac`), continuity at every
   absolutely continuous law (`continuousAt_canonicalOtMeanFieldMap_of_ac`), Borel measurability of
   Haar-AC laws (`measurableSet_absolutelyContinuous`), a.e. measurability under Assumption 2
   (`aemeasurable_canonicalOtMeanFieldMap_of_ae_ac`), and absolute-continuity preservation for
   `Δt ∈ [0, 1)` (`absolutelyContinuous_canonicalOtMeanFieldMap`).

## Main declarations

* `hasFiniteMoment_map_of_ae_dist_eq`, `wowMapOfFiniteMoment`,
  `populationFrechetEnergy_map_eq`, `otMeanFieldVariance_map_le`,
  `otMeanFieldMinVariance_map_le`, `otMeanFieldVariance_map_le_of_otCboUpdate`.
* `canonicalOptimalCoupling`, `canonicalGeodesic`, `canonicalOtMeanFieldMap`,
  `canonicalOtMeanFieldMap_toMeasure`, `dist_canonicalOtMeanFieldMap_target`,
  `canonicalOtMeanFieldMap_one`, `canonicalOtMeanFieldMap_eq_otCboUpdate_of_ac`,
  `continuousAt_canonicalOtMeanFieldMap_of_ac`, `aemeasurable_canonicalOtMeanFieldMap_of_ae_ac`,
  `absolutelyContinuous_canonicalOtMeanFieldMap`, `measurableSet_absolutelyContinuous`.

## Source correspondence

* `main.tex` (Section 5.2, `\label{limit_N}`, lines 509–581):
  * Measurable pushforward map $\Psi_{\Delta t}$ (lines 509–521): `canonicalOtMeanFieldMap`,
    `canonicalOtMeanFieldMap_eq_otCboUpdate_of_ac`, `continuousAt_canonicalOtMeanFieldMap_of_ac`,
    `aemeasurable_canonicalOtMeanFieldMap_of_ae_ac`.
  * Proposition 3 (`\label{prop:consensus}`, lines 553–581): `otMeanFieldVariance_map_le`,
    `otMeanFieldMinVariance_map_le`, `otMeanFieldVariance_map_le_of_otCboUpdate`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient Papers.arxiv_2511_21466

namespace Papers.arxiv_2511_21466

/-! ### 1. Proposition 3: One-step mean-field variance contraction -/

section PropositionThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If $\Psi : \mathcal{P}_2(E) \to \mathcal{P}_2(E)$ is $\rho$-a.e. measurable and contracts
distances to `μBar` by `1 - Δt` with `Δt ∈ [0, 1]`, then the pushforward $\Psi_\# \rho$ has
finite second moment in $\mathcal{P}_2(\mathcal{P}_2(E))$. -/
theorem hasFiniteMoment_map_of_ae_dist_eq (ρ : WassersteinOverWasserstein E)
    (μBar : TauCeti.WassersteinSpace 2 E) {Δt : ℝ} (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1)
    {Ψ : TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E}
    (hΨ_meas : AEMeasurable Ψ
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)))
    (hΨ_dist : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      dist (Ψ μ) μBar = (1 - Δt) * dist μ μBar) :
    TauCeti.HasFiniteMoment 2
      (((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)).map Ψ) := by
  set P : Measure (TauCeti.WassersteinSpace 2 E) :=
    ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
      Measure (TauCeti.WassersteinSpace 2 E))
  rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hΨ_meas μBar]
  have hmem : MemLp (fun μ : TauCeti.WassersteinSpace 2 E ↦ edist μBar μ) 2 P :=
    ρ.hasFiniteMoment.memLp (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
  have haesm : AEStronglyMeasurable (fun μ ↦ edist (Ψ μ) μBar) P :=
    ((continuous_id.edist continuous_const).measurable.comp_aemeasurable
      hΨ_meas).aestronglyMeasurable
  refine hmem.mono'_eNorm haesm ?_
  filter_upwards [hΨ_dist] with μ hμ
  rw [edist_dist, edist_comm μBar μ, edist_dist, hμ]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [hΔt.1, hΔt.2, dist_nonneg (x := μ) (y := μBar)])

/-- Pushforward of $\rho \in \mathcal{P}_2(\mathcal{P}_2(E))$ by an a.e. measurable map `Ψ`
whose pushforward retains finite second moment. -/
def wowMapOfFiniteMoment (ρ : WassersteinOverWasserstein E)
    (Ψ : TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (hΨ : AEMeasurable Ψ
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)))
    (hmom : TauCeti.HasFiniteMoment 2
      (((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)).map Ψ)) :
    WassersteinOverWasserstein E :=
  TauCeti.WassersteinSpace.mk
    ⟨(((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)).map Ψ),
      (Measure.isProbabilityMeasure_map_iff hΨ).2 inferInstance⟩
    hmom

/-- The underlying measure of `wowMapOfFiniteMoment ρ Ψ hΨ hmom` is `ρ.map Ψ`. -/
@[simp]
theorem wowMapOfFiniteMoment_toMeasure (ρ : WassersteinOverWasserstein E)
    (Ψ : TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (hΨ : AEMeasurable Ψ
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)))
    (hmom : TauCeti.HasFiniteMoment 2
      (((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)).map Ψ)) :
    ((wowMapOfFiniteMoment ρ Ψ hΨ hmom :
      ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)) =
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)).map Ψ :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-- Exact change-of-variables identity (`main.tex` lines 571–579): if
$W_2(\Psi(\mu), \bar{\mu}) = (1 - \Delta t) W_2(\mu, \bar{\mu})$ holds $\rho$-a.e., then
$F_{\Psi_\# \rho}(\bar{\mu}) = (1 - \Delta t)^2 F_\rho(\bar{\mu})$. -/
theorem populationFrechetEnergy_map_eq (ρ ρNext : WassersteinOverWasserstein E)
    (μBar : TauCeti.WassersteinSpace 2 E) {Δt : ℝ}
    {Ψ : TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E}
    (hΨ_meas : AEMeasurable Ψ
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)))
    (hNext : ((ρNext : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
      Measure (TauCeti.WassersteinSpace 2 E)) =
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)).map Ψ)
    (hΨ_dist : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      dist (Ψ μ) μBar = (1 - Δt) * dist μ μBar) :
    populationFrechetEnergy ρNext μBar = (1 - Δt) ^ 2 * populationFrechetEnergy ρ μBar := by
  rw [populationFrechetEnergy_def, populationFrechetEnergy_def, hNext]
  have hcont : Continuous (fun μ : TauCeti.WassersteinSpace 2 E ↦ dist μ μBar ^ 2) := by fun_prop
  rw [integral_map hΨ_meas hcont.aestronglyMeasurable]
  have hae : (fun μ : TauCeti.WassersteinSpace 2 E ↦ dist (Ψ μ) μBar ^ 2) =ᵐ[((ρ :
        ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
          Measure (TauCeti.WassersteinSpace 2 E))]
      fun μ ↦ (1 - Δt) ^ 2 * dist μ μBar ^ 2 := by
    filter_upwards [hΨ_dist] with μ hμ
    rw [hμ, mul_pow]
  rw [integral_congr_ae hae, integral_const_mul]
  ring

/-- **Proposition 3 (`\label{prop:consensus}`, general one-step form)**: if `Ψ` is $\rho$-a.e.
measurable and contracts distances to a reference law `μBar` (in particular, a barycenter of `ρ`)
by `1 - Δt` (`Δt ∈ [0, 1]`), then the pushforward $\rho^{\mathrm{next}} = \Psi_\# \rho$ lies in
$\mathcal{P}_2(\mathcal{P}_2(E))$ and every barycenter $\bar{\mu}^{\mathrm{next}}$ of
$\rho^{\mathrm{next}}$ satisfies `otMeanFieldVariance ρNext μBarNext ≤ (1 - Δt) ^ 2 *
otMeanFieldVariance ρ μBar`. -/
theorem otMeanFieldVariance_map_le (ρ : WassersteinOverWasserstein E)
    (μBar : TauCeti.WassersteinSpace 2 E) {Δt : ℝ} (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1)
    {Ψ : TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E}
    (hΨ_meas : AEMeasurable Ψ
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)))
    (hΨ_dist : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      dist (Ψ μ) μBar = (1 - Δt) * dist μ μBar) :
    ∃ ρNext : WassersteinOverWasserstein E,
      ((ρNext : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)) =
        ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
          Measure (TauCeti.WassersteinSpace 2 E)).map Ψ ∧
      ∀ μBarNext : TauCeti.WassersteinSpace 2 E,
        IsMinOn (populationFrechetEnergy ρNext) Set.univ μBarNext →
          otMeanFieldVariance ρNext μBarNext ≤
            (1 - Δt) ^ 2 * otMeanFieldVariance ρ μBar := by
  have hmom := hasFiniteMoment_map_of_ae_dist_eq ρ μBar hΔt hΨ_meas hΨ_dist
  refine ⟨wowMapOfFiniteMoment ρ Ψ hΨ_meas hmom, wowMapOfFiniteMoment_toMeasure _ _ _ _,
    fun μBarNext hμBarNext ↦ ?_⟩
  calc otMeanFieldVariance (wowMapOfFiniteMoment ρ Ψ hΨ_meas hmom) μBarNext
      = populationFrechetEnergy (wowMapOfFiniteMoment ρ Ψ hΨ_meas hmom) μBarNext := rfl
    _ ≤ populationFrechetEnergy (wowMapOfFiniteMoment ρ Ψ hΨ_meas hmom) μBar :=
        hμBarNext (Set.mem_univ μBar)
    _ = (1 - Δt) ^ 2 * populationFrechetEnergy ρ μBar :=
        populationFrechetEnergy_map_eq ρ _ μBar hΨ_meas
          (wowMapOfFiniteMoment_toMeasure _ _ _ _) hΨ_dist
    _ = (1 - Δt) ^ 2 * otMeanFieldVariance ρ μBar := rfl

/-- **Proposition 3 (`\label{prop:consensus}`, choice-free minimal variance form)**: if `Ψ`
contracts distances to a barycenter `μBar` of `ρ` by `1 - Δt`, then
$\mathcal{V}(\rho^{\mathrm{next}}) \le (1 - \Delta t)^2 \mathcal{V}(\rho)$. -/
theorem otMeanFieldMinVariance_map_le (ρ ρNext : WassersteinOverWasserstein E)
    (μBar : TauCeti.WassersteinSpace 2 E)
    (hμBar : IsMinOn (populationFrechetEnergy ρ) Set.univ μBar)
    {Δt : ℝ} {Ψ : TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E}
    (hΨ_meas : AEMeasurable Ψ
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)))
    (hNext : ((ρNext : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
      Measure (TauCeti.WassersteinSpace 2 E)) =
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)).map Ψ)
    (hΨ_dist : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      dist (Ψ μ) μBar = (1 - Δt) * dist μ μBar) :
    otMeanFieldMinVariance ρNext ≤ (1 - Δt) ^ 2 * otMeanFieldMinVariance ρ := by
  calc otMeanFieldMinVariance ρNext
      ≤ populationFrechetEnergy ρNext μBar := otMeanFieldMinVariance_le ρNext μBar
    _ = (1 - Δt) ^ 2 * populationFrechetEnergy ρ μBar :=
        populationFrechetEnergy_map_eq ρ ρNext μBar hΨ_meas hNext hΨ_dist
    _ = (1 - Δt) ^ 2 * otMeanFieldMinVariance ρ := by
        exact congrArg ((1 - Δt) ^ 2 * ·) (otMeanFieldMinVariance_eq_of_isMinOn hμBar).symm

/-- **Proposition 3 specialized to `otCboUpdate`**: if $\Psi(\mu)$ agrees $\rho$-a.e. with
`otCboUpdate Δt μ T` along a Kantorovich optimal transport map `T` from $\mu$ to `μBar`, then the
pushforward $\rho^{\mathrm{next}} = \Psi_\# \rho$ lies in $\mathcal{P}_2(\mathcal{P}_2(E))$ and
satisfies `otMeanFieldVariance ρNext μBarNext ≤ (1 - Δt) ^ 2 * otMeanFieldVariance ρ μBar`. -/
theorem otMeanFieldVariance_map_le_of_otCboUpdate (ρ : WassersteinOverWasserstein E)
    (μBar : TauCeti.WassersteinSpace 2 E)
    {Δt : ℝ} (hΔt : Δt ∈ Set.Ioc (0 : ℝ) 1)
    {Ψ : TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E}
    (hΨ_meas : AEMeasurable Ψ
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)))
    (hΨ_ot : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ∃ (T : E → E)
        (hT : TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((μ : ProbabilityMeasure E) : Measure E)
          ((μBar : ProbabilityMeasure E) : Measure E) T),
        Ψ μ = otCboUpdate Δt μ T (memLp_of_hasLaw_wassersteinSpace μ μBar T hT.toHasLaw)) :
    ∃ ρNext : WassersteinOverWasserstein E,
      ((ρNext : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)) =
        ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
          Measure (TauCeti.WassersteinSpace 2 E)).map Ψ ∧
      ∀ μBarNext : TauCeti.WassersteinSpace 2 E,
        IsMinOn (populationFrechetEnergy ρNext) Set.univ μBarNext →
          otMeanFieldVariance ρNext μBarNext ≤
            (1 - Δt) ^ 2 * otMeanFieldVariance ρ μBar := by
  have hIcc : Δt ∈ Set.Icc (0 : ℝ) 1 := ⟨hΔt.1.le, hΔt.2⟩
  refine otMeanFieldVariance_map_le ρ μBar hIcc hΨ_meas ?_
  filter_upwards [hΨ_ot] with μ ⟨T, hT, hΨeq⟩
  rw [hΨeq]
  exact dist_otCboUpdate_target μ μBar T hT hIcc

end PropositionThree

/-! ### 2. Canonical geodesic map $\Psi_{\Delta t}$, continuity, and AC preservation -/

section CanonicalMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section CanonicalMapBasic

variable [MeasurableSpace E] [BorelSpace E]

/-- Selected $W_2$-optimal coupling between `μ` and `μBar` in $\mathcal{P}_2(E)$. -/
def canonicalOptimalCoupling (μ μBar : TauCeti.WassersteinSpace 2 E) : Measure (E × E) :=
  Classical.choose <|
    TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist two_ne_zero ENNReal.ofNat_ne_top
      ((μ : ProbabilityMeasure E) : Measure E) ((μBar : ProbabilityMeasure E) : Measure E)
      (TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top
        (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ μBar))

/-- Optimality specification for `canonicalOptimalCoupling`. -/
theorem canonicalOptimalCoupling_spec (μ μBar : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsCoupling (canonicalOptimalCoupling μ μBar)
      ((μ : ProbabilityMeasure E) : Measure E) ((μBar : ProbabilityMeasure E) : Measure E) ∧
    eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 (canonicalOptimalCoupling μ μBar) =
      TauCeti.wassersteinEDist 2 ((μ : ProbabilityMeasure E) : Measure E)
        ((μBar : ProbabilityMeasure E) : Measure E) :=
  Classical.choose_spec
    (TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist two_ne_zero ENNReal.ofNat_ne_top
      ((μ : ProbabilityMeasure E) : Measure E) ((μBar : ProbabilityMeasure E) : Measure E)
      (TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top
        (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ μBar)))

/-- `canonicalOptimalCoupling` is optimal for the quadratic cost `‖z.1 - z.2‖ ^ 2 / 2`. -/
theorem isOptimalCoupling_half_sq_canonicalOptimalCoupling
    (μ μBar : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (canonicalOptimalCoupling μ μBar)
      ((μ : ProbabilityMeasure E) : Measure E) ((μBar : ProbabilityMeasure E) : Measure E) := by
  have hspec := canonicalOptimalCoupling_spec μ μBar
  exact TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two <| by
    simpa only [ENNReal.toReal_ofNat] using
      (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top).2 hspec

/-- Selected constant-speed $W_2$ geodesic segment between `μ` and `μBar`. -/
def canonicalGeodesic (μ μBar : TauCeti.WassersteinSpace 2 E) :
    ℝ → TauCeti.WassersteinSpace 2 E :=
  Classical.choose <|
    TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul
      (canonicalOptimalCoupling_spec μ μBar).1 (canonicalOptimalCoupling_spec μ μBar).2

/-- Geodesic segment and pushforward specification for `canonicalGeodesic`. -/
theorem canonicalGeodesic_spec (μ μBar : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsGeodesicSegment (canonicalGeodesic μ μBar) μ μBar ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((canonicalGeodesic μ μBar t : ProbabilityMeasure E) : Measure E) =
        (canonicalOptimalCoupling μ μBar).map fun z : E × E ↦ (1 - t) • z.1 + t • z.2 :=
  Classical.choose_spec
    (TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul
      (canonicalOptimalCoupling_spec μ μBar).1 (canonicalOptimalCoupling_spec μ μBar).2)

/-- Canonical OT mean-field update map $\Psi_{\Delta t}(\mu) =
((1 - \Delta t)\pi_1 + \Delta t \pi_2)_\# \pi_{\mu,\bar{\mu}}$ defined globally on
$\mathcal{P}_2(E)$ via an optimal coupling of $(\mu, \bar{\mu})$. -/
def canonicalOtMeanFieldMap (Δt : ℝ)
    (μBar μ : TauCeti.WassersteinSpace 2 E) : TauCeti.WassersteinSpace 2 E :=
  canonicalGeodesic μ μBar Δt

/-- Underlying pushforward measure of `canonicalOtMeanFieldMap`. -/
theorem canonicalOtMeanFieldMap_toMeasure (Δt : ℝ) (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1)
    (μBar μ : TauCeti.WassersteinSpace 2 E) :
    ((canonicalOtMeanFieldMap Δt μBar μ : ProbabilityMeasure E) : Measure E) =
      (canonicalOptimalCoupling μ μBar).map fun z : E × E ↦ (1 - Δt) • z.1 + Δt • z.2 :=
  (canonicalGeodesic_spec μ μBar).2 Δt hΔt

/-- For every $\mu, \bar{\mu} \in \mathcal{P}_2(E)$ and $\Delta t \in [0, 1]$,
$W_2(\Psi_{\Delta t}(\mu), \bar{\mu}) = (1 - \Delta t) W_2(\mu, \bar{\mu})$. -/
theorem dist_canonicalOtMeanFieldMap_target (Δt : ℝ) (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1)
    (μBar μ : TauCeti.WassersteinSpace 2 E) :
    dist (canonicalOtMeanFieldMap Δt μBar μ) μBar = (1 - Δt) * dist μ μBar := by
  have hγ := (canonicalGeodesic_spec μ μBar).1
  calc dist (canonicalOtMeanFieldMap Δt μBar μ) μBar
      = dist (canonicalGeodesic μ μBar Δt) (canonicalGeodesic μ μBar 1) := by rw [hγ.target]; rfl
    _ = |Δt - 1| * dist μ μBar := hγ.dist_eq Δt hΔt 1 (right_mem_Icc.2 zero_le_one)
    _ = (1 - Δt) * dist μ μBar := by rw [abs_of_nonpos (sub_nonpos.2 hΔt.2), neg_sub]

/-- At `Δt = 1`, `canonicalOtMeanFieldMap` maps every `μ` to `μBar`. -/
@[simp]
theorem canonicalOtMeanFieldMap_one (μBar μ : TauCeti.WassersteinSpace 2 E) :
    canonicalOtMeanFieldMap 1 μBar μ = μBar :=
  (canonicalGeodesic_spec μ μBar).1.target

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise tail domination for convex combinations $(1 - \Delta t) x + \Delta t y$. -/
private theorem indicator_edist_sq_convex_le {Δt : ℝ} (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1)
    (r : ℝ≥0) (z : E × E) :
    {y : E | r < nndist 0 y}.indicator (fun y ↦ edist (0 : E) y ^ (2 : ℝ))
        ((1 - Δt) • z.1 + Δt • z.2) ≤
      {y : E | r ≤ nndist 0 y}.indicator (fun y ↦ edist (0 : E) y ^ (2 : ℝ)) z.1 +
      {y : E | r ≤ nndist 0 y}.indicator (fun y ↦ edist (0 : E) y ^ (2 : ℝ)) z.2 := by
  set w : E := (1 - Δt) • z.1 + Δt • z.2
  by_cases hw : r < nndist 0 w
  · rw [indicator_of_mem hw]
    have hnorm : ‖w‖ ≤ max ‖z.1‖ ‖z.2‖ := by
      have h1 : 0 ≤ 1 - Δt := sub_nonneg.2 hΔt.2
      calc ‖(1 - Δt) • z.1 + Δt • z.2‖
          ≤ ‖(1 - Δt) • z.1‖ + ‖Δt • z.2‖ := norm_add_le _ _
        _ = (1 - Δt) * ‖z.1‖ + Δt * ‖z.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hΔt.1]
        _ ≤ (1 - Δt) * max ‖z.1‖ ‖z.2‖ + Δt * max ‖z.1‖ ‖z.2‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hΔt.1)
        _ = max ‖z.1‖ ‖z.2‖ := by ring
    have hnnd : nndist 0 w ≤ max (nndist 0 z.1) (nndist 0 z.2) := by
      rw [← NNReal.coe_le_coe, coe_nndist, dist_zero_left, NNReal.coe_max,
        coe_nndist, coe_nndist, dist_zero_left, dist_zero_left]
      exact hnorm
    rcases le_total (nndist 0 z.1) (nndist 0 z.2) with h12 | h21
    · have hz2 : r ≤ nndist 0 z.2 := (hw.trans_le (hnnd.trans_eq (max_eq_right h12))).le
      have he2 : edist (0 : E) w ≤ edist (0 : E) z.2 := by
        rw [edist_nndist, edist_nndist]
        exact ENNReal.coe_le_coe.2 (hnnd.trans_eq (max_eq_right h12))
      have hpow : edist (0 : E) w ^ (2 : ℝ) ≤ edist (0 : E) z.2 ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow he2 zero_le_two
      exact hpow.trans ((indicator_of_mem hz2 (fun y : E ↦ edist (0 : E) y ^ (2 : ℝ))).symm.trans_le
        le_add_self)
    · have hz1 : r ≤ nndist 0 z.1 := (hw.trans_le (hnnd.trans_eq (max_eq_left h21))).le
      have he1 : edist (0 : E) w ≤ edist (0 : E) z.1 := by
        rw [edist_nndist, edist_nndist]
        exact ENNReal.coe_le_coe.2 (hnnd.trans_eq (max_eq_left h21))
      have hpow : edist (0 : E) w ^ (2 : ℝ) ≤ edist (0 : E) z.1 ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow he1 zero_le_two
      exact hpow.trans ((indicator_of_mem hz1 (fun y : E ↦ edist (0 : E) y ^ (2 : ℝ))).symm.trans_le
        le_self_add)
  · rw [indicator_of_notMem hw]
    exact bot_le

/-- Tail integral of `canonicalOtMeanFieldMap Δt μBar μ` beyond radius `r` is bounded by the
sum of the tails of `μ` and `μBar`. -/
private theorem setLIntegral_edist_sq_canonicalOtMeanFieldMap_le
    {Δt : ℝ} (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1) (μBar μ : TauCeti.WassersteinSpace 2 E) (r : ℝ≥0) :
    ∫⁻ y in {y : E | r < nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
        ∂((canonicalOtMeanFieldMap Δt μBar μ : ProbabilityMeasure E) : Measure E) ≤
      ∫⁻ y in {y : E | r ≤ nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
        ∂((μ : ProbabilityMeasure E) : Measure E) +
      ∫⁻ y in {y : E | r ≤ nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
        ∂((μBar : ProbabilityMeasure E) : Measure E) := by
  set g : E × E → E := fun z ↦ (1 - Δt) • z.1 + Δt • z.2
  have hg : Continuous g := by fun_prop
  have hSlt : MeasurableSet {y : E | r < nndist 0 y} :=
    measurableSet_lt measurable_const (continuous_const.nndist continuous_id).measurable
  have hSle : MeasurableSet {y : E | r ≤ nndist 0 y} :=
    measurableSet_le measurable_const (continuous_const.nndist continuous_id).measurable
  have hf : Measurable fun y : E ↦ edist (0 : E) y ^ (2 : ℝ) :=
    (continuous_const.edist continuous_id).measurable.pow_const _
  have hspec := (canonicalOptimalCoupling_spec μ μBar).1
  rw [canonicalOtMeanFieldMap_toMeasure Δt hΔt, ← lintegral_indicator hSlt,
    lintegral_map (hf.indicator hSlt) hg.measurable]
  calc ∫⁻ z, {y : E | r < nndist 0 y}.indicator (fun y ↦ edist (0 : E) y ^ (2 : ℝ)) (g z)
        ∂canonicalOptimalCoupling μ μBar
      ≤ ∫⁻ z, ({y : E | r ≤ nndist 0 y}.indicator (fun y ↦ edist (0 : E) y ^ (2 : ℝ)) z.1 +
          {y : E | r ≤ nndist 0 y}.indicator (fun y ↦ edist (0 : E) y ^ (2 : ℝ)) z.2)
          ∂canonicalOptimalCoupling μ μBar :=
        lintegral_mono fun z ↦ indicator_edist_sq_convex_le hΔt r z
    _ = ∫⁻ z, {y : E | r ≤ nndist 0 y}.indicator (fun y ↦ edist (0 : E) y ^ (2 : ℝ)) z.1
          ∂canonicalOptimalCoupling μ μBar +
        ∫⁻ z, {y : E | r ≤ nndist 0 y}.indicator (fun y ↦ edist (0 : E) y ^ (2 : ℝ)) z.2
          ∂canonicalOptimalCoupling μ μBar :=
        lintegral_add_left ((hf.indicator hSle).comp measurable_fst) _
    _ = ∫⁻ y in {y : E | r ≤ nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
          ∂((μ : ProbabilityMeasure E) : Measure E) +
        ∫⁻ y in {y : E | r ≤ nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
          ∂((μBar : ProbabilityMeasure E) : Measure E) := by
        rw [← lintegral_map (hf.indicator hSle) measurable_fst,
          ← lintegral_map (hf.indicator hSle) measurable_snd,
          ← Measure.fst, ← Measure.snd, hspec.fst_eq, hspec.snd_eq,
          lintegral_indicator hSle, lintegral_indicator hSle]

end CanonicalMapBasic

section CanonicalMapAC

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Whenever $\mu \ll \mathrm{volume}$, `canonicalOtMeanFieldMap Δt μBar μ` coincides with
`otCboUpdate Δt μ T` for EVERY Kantorovich optimal transport map `T` from $\mu$ to $\bar{\mu}$. -/
theorem canonicalOtMeanFieldMap_eq_otCboUpdate_of_ac (Δt : ℝ) (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1)
    (μBar μ : TauCeti.WassersteinSpace 2 E)
    (hμ : ((μ : ProbabilityMeasure E) : Measure E) ≪ volume)
    (T : E → E)
    (hT : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((μ : ProbabilityMeasure E) : Measure E)
      ((μBar : ProbabilityMeasure E) : Measure E) T) :
    canonicalOtMeanFieldMap Δt μBar μ =
      otCboUpdate Δt μ T (memLp_of_hasLaw_wassersteinSpace μ μBar T hT.toHasLaw) := by
  have hc : Continuous (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) :=
    TauCeti.continuous_ofReal_norm_sub_sq_div_two
  have hopt_T : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (TauCeti.graphPlan T ((μ : ProbabilityMeasure E) : Measure E))
      ((μ : ProbabilityMeasure E) : Measure E) ((μBar : ProbabilityMeasure E) : Measure E) :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT.toHasLaw
      hc.measurable.aemeasurable).1 hT
  have hπ_eq : canonicalOptimalCoupling μ μBar =
      TauCeti.graphPlan T ((μ : ProbabilityMeasure E) : Measure E) :=
    (isOptimalCoupling_half_sq_canonicalOptimalCoupling μ μBar).unique (ρ := volume) hμ hopt_T
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ μBar)
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [canonicalOtMeanFieldMap_toMeasure Δt hΔt, hπ_eq, otCboUpdate_toMeasure, otCboNextMeasure_def,
    TauCeti.graphPlan_def, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (TauCeti.aemeasurable_prodMk_self hT.aemeasurable)]
  rfl

/-- **Continuity at absolutely continuous laws**: for every $\mu \in \mathcal{P}_2(E)$ with
$\mu \ll \mathrm{volume}$, the canonical geodesic map $\Psi_{\Delta t}$ is continuous at $\mu$
in the $W_2$ metric. -/
theorem continuousAt_canonicalOtMeanFieldMap_of_ac (Δt : ℝ) (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1)
    (μBar μ : TauCeti.WassersteinSpace 2 E)
    (hμ : ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) :
    ContinuousAt (canonicalOtMeanFieldMap Δt μBar) μ := by
  refine Filter.tendsto_of_subseq_tendsto fun μs hμs ↦ ?_
  set c : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  set g : E × E → E := fun z ↦ (1 - Δt) • z.1 + Δt • z.2
  have hg : Continuous g := by fun_prop
  set πs : ℕ → ProbabilityMeasure (E × E) := fun n ↦
    ⟨canonicalOptimalCoupling (μs n) μBar,
      (canonicalOptimalCoupling_spec (μs n) μBar).1.isProbabilityMeasure⟩
  have hcost_eq (ν : TauCeti.WassersteinSpace 2 E) :
      TauCeti.transportCost c ((ν : ProbabilityMeasure E) : Measure E)
        ((μBar : ProbabilityMeasure E) : Measure E) =
        (2 : ℝ≥0∞)⁻¹ * edist ν μBar ^ (2 : ℝ) := by
    have h2 := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top ((ν : ProbabilityMeasure E) : Measure E)
      ((μBar : ProbabilityMeasure E) : Measure E)
    rw [ENNReal.toReal_ofNat, ← TauCeti.WassersteinSpace.edist_def,
      funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
      TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top] at h2
    rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hcost_lim : Tendsto
      (fun n ↦ TauCeti.transportCost c ((μs n : ProbabilityMeasure E) : Measure E)
        ((μBar : ProbabilityMeasure E) : Measure E))
      atTop (𝓝 (TauCeti.transportCost c ((μ : ProbabilityMeasure E) : Measure E)
        ((μBar : ProbabilityMeasure E) : Measure E))) := by
    simp_rw [hcost_eq]
    have hed : Tendsto (fun n ↦ edist (μs n) μBar) atTop (𝓝 (edist μ μBar)) :=
      ((continuous_id.edist continuous_const).tendsto μ).comp hμs
    exact ENNReal.Tendsto.const_mul (ENNReal.continuous_rpow_const.tendsto _ |>.comp hed)
      (Or.inr (ENNReal.inv_ne_top.2 two_ne_zero))
  obtain ⟨πLim, φ, hφ, hπLim_tendsto, hπLim_opt⟩ :=
    TauCeti.exists_isOptimalCoupling_tendsto_of_polishSpace (πs := πs)
      (TauCeti.isCostLiminfStable_const
        TauCeti.continuous_ofReal_norm_sub_sq_div_two.lowerSemicontinuous)
      (hcost_lim.limsup_eq.le)
      ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp hμs)
      tendsto_const_nhds
      (Eventually.of_forall fun n ↦ isOptimalCoupling_half_sq_canonicalOptimalCoupling (μs n) μBar)
  have hπLim_eq : πLim.toMeasure = canonicalOptimalCoupling μ μBar :=
    hπLim_opt.unique (ρ := volume) hμ (isOptimalCoupling_half_sq_canonicalOptimalCoupling μ μBar)
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ μBar)
  have hweak : Tendsto
      (fun n ↦ (canonicalOtMeanFieldMap Δt μBar (μs (φ n)) : ProbabilityMeasure E))
      atTop (𝓝 (canonicalOtMeanFieldMap Δt μBar μ : ProbabilityMeasure E)) := by
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (πs ∘ φ) πLim
      hπLim_tendsto hg
    have hfn : (fun n ↦ ((πs ∘ φ) n).map g) =
        fun n ↦ (canonicalOtMeanFieldMap Δt μBar (μs (φ n)) : ProbabilityMeasure E) := by
      ext1 n
      apply ProbabilityMeasure.toMeasure_injective
      rw [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
      exact (canonicalOtMeanFieldMap_toMeasure Δt hΔt μBar (μs (φ n))).symm
    have hlim_eq : πLim.map g =
        (canonicalOtMeanFieldMap Δt μBar μ : ProbabilityMeasure E) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, hπLim_eq, canonicalOtMeanFieldMap_toMeasure Δt hΔt]
    rwa [hfn, hlim_eq] at hmap
  refine ⟨φ, (TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
    (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top (0 : E)).2 ⟨hweak, ?_⟩⟩
  simp only [ENNReal.toReal_ofNat]
  refine TauCeti.tendsto_lintegral_edist_rpow (by norm_num : (0 : ℝ) < 2) hweak (0 : E)
    fun ε hε ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨R₁, hR₁⟩ := TauCeti.WassersteinSpace.exists_setLIntegral_edist_rpow_le
    (hμs.comp hφ.tendsto_atTop) (0 : E) hε2
  obtain ⟨R₂, hR₂⟩ := TauCeti.WassersteinSpace.exists_setLIntegral_edist_rpow_le
    (L := (atTop : Filter ℕ)) (μs := fun _ ↦ μBar) tendsto_const_nhds (0 : E) hε2
  simp only [ENNReal.toReal_ofNat] at hR₁ hR₂
  refine ⟨max R₁ R₂, ?_⟩
  filter_upwards [hR₁, hR₂] with n hn₁ hn₂
  calc ∫⁻ y in {y : E | max R₁ R₂ < nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
        ∂((canonicalOtMeanFieldMap Δt μBar (μs (φ n)) : ProbabilityMeasure E) : Measure E)
      ≤ ∫⁻ y in {y : E | max R₁ R₂ ≤ nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
          ∂((μs (φ n) : ProbabilityMeasure E) : Measure E) +
        ∫⁻ y in {y : E | max R₁ R₂ ≤ nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
          ∂((μBar : ProbabilityMeasure E) : Measure E) :=
        setLIntegral_edist_sq_canonicalOtMeanFieldMap_le hΔt μBar (μs (φ n)) (max R₁ R₂)
    _ ≤ ∫⁻ y in {y : E | R₁ ≤ nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
          ∂((μs (φ n) : ProbabilityMeasure E) : Measure E) +
        ∫⁻ y in {y : E | R₂ ≤ nndist 0 y}, edist (0 : E) y ^ (2 : ℝ)
          ∂((μBar : ProbabilityMeasure E) : Measure E) :=
        add_le_add
          (lintegral_mono_set fun _ hy ↦ (le_max_left R₁ R₂).trans hy)
          (lintegral_mono_set fun _ hy ↦ (le_max_right R₁ R₂).trans hy)
    _ ≤ ε / 2 + ε / 2 := add_le_add hn₁ hn₂
    _ = ε := ENNReal.add_halves ε

/-- Under Assumption 2 ($\rho$-a.e. particle law is absolutely continuous with respect to
`volume`), `canonicalOtMeanFieldMap Δt μBar` is $\rho$-a.e. measurable. -/
theorem aemeasurable_canonicalOtMeanFieldMap_of_ae_ac (Δt : ℝ) (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1)
    (μBar : TauCeti.WassersteinSpace 2 E) (ρ : WassersteinOverWasserstein E)
    (hρ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) :
    AEMeasurable (canonicalOtMeanFieldMap Δt μBar)
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)) := by
  set P : Measure (TauCeti.WassersteinSpace 2 E) :=
    ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
      Measure (TauCeti.WassersteinSpace 2 E))
  set S : Set (TauCeti.WassersteinSpace 2 E) :=
    {μ : TauCeti.WassersteinSpace 2 E | ContinuousAt (canonicalOtMeanFieldMap Δt μBar) μ}
  have hS : MeasurableSet S := measurableSet_of_continuousAt _
  have hP_ae : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂P, μ ∈ S :=
    hρ.mono fun μ hμ ↦ continuousAt_canonicalOtMeanFieldMap_of_ac Δt hΔt μBar μ hμ
  have hrest : P.restrict S = P := Measure.restrict_eq_self_of_ae_mem hP_ae
  exact hrest ▸ ContinuousOn.aemeasurable (fun μ hμ ↦ hμ.continuousWithinAt) hS

/-- **Preservation of absolute continuity along displacement interpolants**: for `Δt ∈ [0, 1)`
and $\mu \ll \mathrm{volume}$, `canonicalOtMeanFieldMap Δt μBar μ ≪ volume`. -/
theorem absolutelyContinuous_canonicalOtMeanFieldMap (Δt : ℝ) (hΔt : Δt ∈ Set.Ico (0 : ℝ) 1)
    (μBar μ : TauCeti.WassersteinSpace 2 E)
    (hμ : ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) :
    ((canonicalOtMeanFieldMap Δt μBar μ : ProbabilityMeasure E) :
      Measure E) ≪ volume := by
  have hres := by
    open TauCeti in
    exact
      exists_isKantorovichOptimalTransportMap_gradient_and_rnDeriv_ae_eq_map_smul_add_smul_gradient
        (ρ := volume) hμ (TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ μBar)
  obtain ⟨u, -, -, -, hT, ⟨_H, -, hinterp⟩⟩ := hres
  have hEq := canonicalOtMeanFieldMap_eq_otCboUpdate_of_ac Δt ⟨hΔt.1, hΔt.2.le⟩ μBar μ hμ
    (∇ fun x ↦ (u x).toReal) hT
  rw [hEq, otCboUpdate_toMeasure, otCboNextMeasure_def]
  exact (hinterp Δt hΔt.1 hΔt.2).1

/-- The set of Lebesgue-absolutely continuous laws in $\mathcal{P}_2(E)$ is Borel measurable. -/
theorem measurableSet_absolutelyContinuous :
    MeasurableSet {μ : TauCeti.WassersteinSpace 2 E |
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume} := by
  classical
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis E
  have : Countable B := hB_count
  have hB_ne : Nonempty B := by
    obtain ⟨b, hbB, -, -⟩ :=
      hB_basis.mem_nhds_iff.1 (IsOpen.mem_nhds isOpen_univ (Set.mem_univ (0 : E)))
    exact ⟨⟨b, hbB⟩⟩
  let U : Finset B → Set E := fun s ↦ ⋃ b ∈ s, (b : Set E)
  have hU_open : ∀ s : Finset B, IsOpen (U s) := fun s ↦
    isOpen_biUnion fun b _ ↦ hB_basis.isOpen b.2
  have hchar : {μ : TauCeti.WassersteinSpace 2 E |
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume} =
      ⋂ k : ℕ, ⋃ n : ℕ, ⋂ s : Finset B,
        ⋂ (_ : volume (U s) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹),
          {μ : TauCeti.WassersteinSpace 2 E |
            ((μ : ProbabilityMeasure E) : Measure E) (U s) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hμ k
      have hε : (((k + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ 0 :=
        ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
      obtain ⟨δ, hδ, hδ_spec⟩ := hμ.exists_pos_measure_lt_of_measure_lt hε
      obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
      refine ⟨m, fun s hs ↦ (hδ_spec (U s) (hs.trans ?_)).le⟩
      exact (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ m)).trans_lt hm
    · intro H A hA
      refine le_antisymm ?_ bot_le
      by_contra hpos
      have hne : ((μ : ProbabilityMeasure E) : Measure E) A ≠ 0 := fun h0 ↦ hpos (h0.le)
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hne
      obtain ⟨n, hn⟩ := H k
      have hlt : volume A < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [hA]
        exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
      obtain ⟨W, hAW, hW_open, hW_vol⟩ := A.exists_isOpen_lt_of_lt _ hlt
      obtain ⟨e, he_surj⟩ := exists_surjective_nat B
      let s : ℕ → Finset B := fun m ↦ ((Finset.range m).image e).filter fun b ↦ (b : Set E) ⊆ W
      have hs_mono : Monotone fun m ↦ U (s m) := fun m₁ m₂ hm ↦
        biUnion_subset_biUnion_left fun b hb ↦ by
          rcases Finset.mem_filter.1 hb with ⟨hbimg, hbW⟩
          rcases Finset.mem_image.1 hbimg with ⟨j, hj, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨j, Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hm), rfl⟩, hbW⟩
      have hs_union : (⋃ m, U (s m)) = W := by
        ext x
        simp only [mem_iUnion, U]
        constructor
        · rintro ⟨m, b, hb, hxb⟩
          exact (Finset.mem_filter.1 hb).2 hxb
        · intro hxW
          obtain ⟨b, hbB, hxb, hbW⟩ := hB_basis.mem_nhds_iff.1 (hW_open.mem_nhds hxW)
          obtain ⟨j, hj⟩ := he_surj ⟨b, hbB⟩
          refine ⟨j + 1, ⟨b, hbB⟩, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨j, Finset.mem_range.2 (Nat.lt_succ_self j), hj⟩, hbW⟩, hxb⟩
      have hW_le : ((μ : ProbabilityMeasure E) : Measure E) W ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [← hs_union, hs_mono.measure_iUnion]
        refine iSup_le fun m ↦ hn (s m) ?_
        have hsub : U (s m) ⊆ W := iUnion₂_subset fun b hb ↦ (Finset.mem_filter.1 hb).2
        exact (measure_mono hsub).trans_lt hW_vol
      have hA_le : ((μ : ProbabilityMeasure E) : Measure E) A ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        (measure_mono hAW).trans hW_le
      have hle_k : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (k : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ k)
      exact not_lt_of_ge (hA_le.trans hle_k) hk
  rw [hchar]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hm : Measurable fun μ : TauCeti.WassersteinSpace 2 E ↦
      ((μ : ProbabilityMeasure E) : Measure E) (U s) :=
    (Measure.measurable_coe (hU_open s).measurableSet).comp
      (measurable_subtype_coe.comp TauCeti.WassersteinSpace.measurable_toProbabilityMeasure)
  exact measurableSet_le hm measurable_const

end CanonicalMapAC

end CanonicalMap

end Papers.arxiv_2511_21466
