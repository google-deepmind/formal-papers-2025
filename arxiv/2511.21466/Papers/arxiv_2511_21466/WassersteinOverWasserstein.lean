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

public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalLimit
public import PaperLib.MeasureTheory.OptimalTransport.LocationScatterBarycenter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Barycenter.Uniqueness.Euclidean
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PopulationBarycenter
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Separable
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Wasserstein-over-Wasserstein Space and Population Fréchet Barycenters

This module formalizes the Wasserstein-over-Wasserstein space $\mathcal{P}_2(\mathcal{P}_2(E))$
and population barycenter theory (Assumptions 1 and 2) from Section 5.2 (*The infinite particle
model ($N \to \infty$)*) of De Deyn, Herty, and Samaey (`arXiv:2511.21466v3`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Wasserstein-over-Wasserstein space $\mathcal{P}_2(\mathcal{P}_2(E))$**: canonical carrier
   `WassersteinOverWasserstein E = TauCeti.WassersteinSpace 2 (TauCeti.WassersteinSpace 2 E)`,
   Dirac embedding `MeasureTheory.diracWassersteinLaw 2`, equivalence with the finite
   second-moment condition $\int_X W_2^2(\mu, \delta_0)\,d\rho(\mu) < \infty$, square-distance
   integrability, and the Wasserstein-over-Wasserstein distance bound
   $\mathbb{W}_2^2(\rho, \phi) \le \int W_2^2(\mu, \nu)\,d\Gamma(\mu, \nu)$.
2. **Population barycenter functional $F_\rho$, Assumption 1, and Assumption 2**: equivalence
   between global minimizers of `populationFrechetEnergy` and `TauCeti.IsFrechetBarycenter 2`,
   unconditional existence of a barycenter $\bar{\mu}$ (Assumption 1), uniqueness whenever
   $\rho$ gives positive mass (in particular full measure) to Haar-absolutely continuous laws
   (Assumption 2), and the mean-field variance functionals `otMeanFieldVariance` and
   `otMeanFieldMinVariance`.

## Main declarations

* `WassersteinOverWasserstein`,
  `hasFiniteMoment_iff_lintegral_dist_dirac_sq_ne_top`, `integrable_dist_sq_of_wow`,
  `integrable_dist_sq_of_wow_coupling`, `wow_dist_def`, `wow_dist_sq_le_integral`.
* `populationFrechetEnergy`, `isMinOn_populationFrechetEnergy_iff_isFrechetBarycenter`,
  `exists_isMinOn_populationFrechetEnergy`,
  `subsingleton_isMinOn_populationFrechetEnergy_of_pos_ac`,
  `subsingleton_isMinOn_populationFrechetEnergy_of_ae_ac`,
  `existsUnique_isMinOn_populationFrechetEnergy_of_ae_ac`,
  `otMeanFieldVariance`, `otMeanFieldMinVariance`, `otMeanFieldMinVariance_eq_of_isMinOn`,
  `otMeanFieldMinVariance_diracWassersteinLaw`.

## Source correspondence

* `main.tex` (Section 5.2, `\label{limit_N}`, lines 490–508):
  * $\mathcal{P}_2(\mathcal{P}_2(E))$ and $\mathbb{W}_2$ (lines 490–502):
    `WassersteinOverWasserstein`, `hasFiniteMoment_iff_lintegral_dist_dirac_sq_ne_top`,
    `wow_dist_def`, `wow_dist_sq_le_integral`.
  * Assumption 1, $F_\rho$, and Assumption 2 (lines 503–508):
    `populationFrechetEnergy`, `exists_isMinOn_populationFrechetEnergy`,
    `subsingleton_isMinOn_populationFrechetEnergy_of_ae_ac`,
    `existsUnique_isMinOn_populationFrechetEnergy_of_ae_ac`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_21466

/-- Scoped finiteness instance `2 ≠ ∞` in `ℝ≥0∞` for `P₂(P₂(E))` Borel/separability synthesis. -/
scoped instance instFactTwoNeTop : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-! ### 1. Wasserstein-over-Wasserstein space $\mathcal{P}_2(\mathcal{P}_2(E))$ -/

section WassersteinOverWassersteinSpace

/-- The canonical Wasserstein-over-Wasserstein space $\mathcal{P}_2(\mathcal{P}_2(E))$ of
probability measures on $\mathcal{P}_2(E)$ with finite second moment. -/
abbrev WassersteinOverWasserstein (E : Type*) [MeasurableSpace E] [PseudoMetricSpace E]
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E] :=
  TauCeti.WassersteinSpace 2 (TauCeti.WassersteinSpace 2 E)

section BasicWoW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A probability measure `P` on $\mathcal{P}_2(E)$ has finite second moment if and only if
$\int_{\mathcal{P}_2(E)} W_2^2(\mu, \delta_0)\, dP(\mu) < \infty$ (`main.tex` line 492). -/
theorem hasFiniteMoment_iff_lintegral_dist_dirac_sq_ne_top
    (P : Measure (TauCeti.WassersteinSpace 2 E)) [IsProbabilityMeasure P] :
    TauCeti.HasFiniteMoment 2 P ↔
      ∫⁻ μ, ENNReal.ofReal (dist μ (MeasureTheory.diracWassersteinLaw 2 (0 : E)) ^ 2) ∂P ≠
        ∞ := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (MeasureTheory.diracWassersteinLaw 2 (0 : E)) P]
  have hcongr : (fun μ : TauCeti.WassersteinSpace 2 E ↦
      edist (MeasureTheory.diracWassersteinLaw 2 (0 : E)) μ ^ (2 : ℝ≥0∞).toReal) =
      fun μ ↦ ENNReal.ofReal (dist μ (MeasureTheory.diracWassersteinLaw 2 (0 : E)) ^ 2) := by
    ext μ
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, edist_comm, edist_dist,
      ENNReal.ofReal_pow dist_nonneg]
  rw [hcongr]

/-- For every $\rho \in \mathcal{P}_2(\mathcal{P}_2(E))$ and $\nu \in \mathcal{P}_2(E)$, the
squared Wasserstein distance $\mu \mapsto W_2^2(\mu, \nu)$ is integrable under $\rho$. -/
theorem integrable_dist_sq_of_wow (ρ : WassersteinOverWasserstein E)
    (ν : TauCeti.WassersteinSpace 2 E) :
    Integrable (fun μ : TauCeti.WassersteinSpace 2 E ↦ dist μ ν ^ 2)
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    TauCeti.WassersteinSpace.integrable_dist_rpow ρ ν

/-- For every coupling $\Gamma$ of $\rho, \phi \in \mathcal{P}_2(\mathcal{P}_2(E))$, the
squared Wasserstein cost $(\mu, \nu) \mapsto W_2^2(\mu, \nu)$ is integrable under $\Gamma$. -/
theorem integrable_dist_sq_of_wow_coupling {ρ φ : WassersteinOverWasserstein E}
    {Γ : Measure (TauCeti.WassersteinSpace 2 E × TauCeti.WassersteinSpace 2 E)}
    (hΓ : TauCeti.IsCoupling Γ
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E))
      ((φ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E))) :
    Integrable (fun z : TauCeti.WassersteinSpace 2 E × TauCeti.WassersteinSpace 2 E ↦
      dist z.1 z.2 ^ 2) Γ := by
  set ν₀ : TauCeti.WassersteinSpace 2 E := MeasureTheory.diracWassersteinLaw 2 (0 : E)
  have h1 : Integrable (fun z : TauCeti.WassersteinSpace 2 E × TauCeti.WassersteinSpace 2 E ↦
      dist z.1 ν₀ ^ 2) Γ :=
    hΓ.measurePreserving_fst.integrable_comp_of_integrable (integrable_dist_sq_of_wow ρ ν₀)
  have h2 : Integrable (fun z : TauCeti.WassersteinSpace 2 E × TauCeti.WassersteinSpace 2 E ↦
      dist z.2 ν₀ ^ 2) Γ :=
    hΓ.measurePreserving_snd.integrable_comp_of_integrable (integrable_dist_sq_of_wow φ ν₀)
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
    (by fun_prop : Continuous fun z : TauCeti.WassersteinSpace 2 E ×
      TauCeti.WassersteinSpace 2 E ↦ dist z.1 z.2 ^ 2).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : dist z.1 z.2 ≤ dist z.1 ν₀ + dist z.2 ν₀ := by
    simpa only [dist_comm z.2 ν₀] using dist_triangle z.1 ν₀ z.2
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (dist z.1 ν₀ - dist z.2 ν₀), dist_nonneg (x := z.1) (y := z.2)]

/-- The Wasserstein-over-Wasserstein distance on $\mathcal{P}_2(\mathcal{P}_2(E))$ equals the
real value of `TauCeti.wassersteinEDist 2`. -/
theorem wow_dist_def (ρ φ : WassersteinOverWasserstein E) :
    dist ρ φ = (TauCeti.wassersteinEDist 2
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E))
      ((φ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E))).toReal :=
  TauCeti.WassersteinSpace.dist_def ρ φ

/-- For any coupling $\Gamma \in \Pi(\rho, \phi)$ of two laws
$\rho, \phi \in \mathcal{P}_2(\mathcal{P}_2(E))$,
$\mathbb{W}_2^2(\rho, \phi) \le \int W_2^2(\mu, \nu)\,d\Gamma(\mu, \nu)$ (`main.tex` line 496).
-/
theorem wow_dist_sq_le_integral {ρ φ : WassersteinOverWasserstein E}
    {Γ : Measure (TauCeti.WassersteinSpace 2 E × TauCeti.WassersteinSpace 2 E)}
    (hΓ : TauCeti.IsCoupling Γ
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E))
      ((φ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E))) :
    dist ρ φ ^ 2 ≤ ∫ z, dist z.1 z.2 ^ 2 ∂Γ := by
  have hi := integrable_dist_sq_of_wow_coupling hΓ
  have hW := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top hΓ
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hW
  have hlint : ∫⁻ z, edist z.1 z.2 ^ 2 ∂Γ = ENNReal.ofReal (∫ z, dist z.1 z.2 ^ 2 ∂Γ) := by
    rw [show (fun z : TauCeti.WassersteinSpace 2 E × TauCeti.WassersteinSpace 2 E ↦
          edist z.1 z.2 ^ 2) = fun z ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2) from funext fun z ↦ by
        rw [edist_dist, ENNReal.ofReal_pow dist_nonneg],
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rw [hlint, ← TauCeti.WassersteinSpace.edist_def, edist_dist,
    ← ENNReal.ofReal_pow dist_nonneg] at hW
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 hW

end BasicWoW

end WassersteinOverWassersteinSpace

/-! ### 2. Population barycenter functional $F_\rho$, Assumption 1, and Assumption 2 -/

section PopulationBarycenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section GeneralBarycenter

variable [MeasurableSpace E] [BorelSpace E]

/-- Population Fréchet barycenter objective
$F_\rho(\nu) = \frac{1}{2} \int_{\mathcal{P}_2(E)} W_2^2(\mu, \nu)\, d\rho(\mu)$
(`main.tex` line 505). -/
def populationFrechetEnergy (ρ : WassersteinOverWasserstein E)
    (ν : TauCeti.WassersteinSpace 2 E) : ℝ :=
  (1 / 2 : ℝ) * ∫ μ, dist μ ν ^ 2 ∂((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
    Measure (TauCeti.WassersteinSpace 2 E))

/-- Definitional equation for `populationFrechetEnergy`. -/
theorem populationFrechetEnergy_def (ρ : WassersteinOverWasserstein E)
    (ν : TauCeti.WassersteinSpace 2 E) :
    populationFrechetEnergy ρ ν =
      (1 / 2 : ℝ) * ∫ μ, dist μ ν ^ 2 ∂((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)) := rfl

/-- `populationFrechetEnergy` is always nonnegative. -/
theorem populationFrechetEnergy_nonneg (ρ : WassersteinOverWasserstein E)
    (ν : TauCeti.WassersteinSpace 2 E) :
    0 ≤ populationFrechetEnergy ρ ν :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The Fréchet power functional `TauCeti.frechetPower 2 ρ ν` equals
`ENNReal.ofReal (2 * populationFrechetEnergy ρ ν)`. -/
theorem frechetPower_eq_ofReal_two_mul_populationFrechetEnergy
    (ρ : WassersteinOverWasserstein E) (ν : TauCeti.WassersteinSpace 2 E) :
    TauCeti.frechetPower 2
      ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)) ν =
      ENNReal.ofReal (2 * populationFrechetEnergy ρ ν) := by
  rw [TauCeti.frechetPower_def, populationFrechetEnergy_def]
  have hmul : (2 : ℝ) * ((1 / 2 : ℝ) *
      ∫ μ, dist μ ν ^ 2 ∂((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E))) =
      ∫ μ, dist μ ν ^ 2 ∂((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)) := by ring
  rw [hmul, ofReal_integral_eq_lintegral_ofReal (integrable_dist_sq_of_wow ρ ν)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun μ ↦ ?_
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, edist_comm, edist_dist,
    ENNReal.ofReal_pow dist_nonneg]

/-- Global minimizers of `populationFrechetEnergy ρ` coincide with `2`-Fréchet barycenters
`TauCeti.IsFrechetBarycenter 2 ρ`. -/
theorem isMinOn_populationFrechetEnergy_iff_isFrechetBarycenter
    (ρ : WassersteinOverWasserstein E) (ν : TauCeti.WassersteinSpace 2 E) :
    IsMinOn (populationFrechetEnergy ρ) Set.univ ν ↔
      TauCeti.IsFrechetBarycenter 2
        ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
          Measure (TauCeti.WassersteinSpace 2 E)) ν := by
  set P : Measure (TauCeti.WassersteinSpace 2 E) :=
    ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
      Measure (TauCeti.WassersteinSpace 2 E))
  have hm : ∀ z : TauCeti.WassersteinSpace 2 E,
      AEMeasurable (fun μ : TauCeti.WassersteinSpace 2 E ↦ edist z μ) P := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hrad : TauCeti.frechetRadius 2 P ν ≠ ∞ := by
    intro htop
    have h := TauCeti.frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm ν)
    rw [htop, ENNReal.top_rpow_of_pos (by simp),
      frechetPower_eq_ofReal_two_mul_populationFrechetEnergy ρ ν] at h
    exact ENNReal.ofReal_ne_top h.symm
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm,
    and_iff_right hrad, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [frechetPower_eq_ofReal_two_mul_populationFrechetEnergy ρ ν,
    frechetPower_eq_ofReal_two_mul_populationFrechetEnergy ρ z,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (populationFrechetEnergy_nonneg ρ z))]
  constructor <;> intro h <;> linarith

/-- **Assumption 1 (unconditional existence of population barycenter)**: every
$\rho \in \mathcal{P}_2(\mathcal{P}_2(E))$ admits a global minimizer $\bar{\mu} \in
\mathcal{P}_2(E)$ of `populationFrechetEnergy ρ` (Le Gouic–Loubes). -/
theorem exists_isMinOn_populationFrechetEnergy (ρ : WassersteinOverWasserstein E) :
    ∃ μBar : TauCeti.WassersteinSpace 2 E,
      IsMinOn (populationFrechetEnergy ρ) Set.univ μBar := by
  obtain ⟨μBar, hμBar⟩ := TauCeti.WassersteinSpace.exists_isFrechetBarycenter
    ENNReal.ofNat_ne_top
    ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
      Measure (TauCeti.WassersteinSpace 2 E))
    ρ.hasFiniteMoment
  exact ⟨μBar, (isMinOn_populationFrechetEnergy_iff_isFrechetBarycenter ρ μBar).2 hμBar⟩

/-- Mean-field variance $\mathcal{V}(\rho) = \frac{1}{2} \int W_2^2(\mu, \bar{\mu})\, d\rho(\mu)$
evaluated at a candidate barycenter `μBar` (`main.tex` line 556). -/
def otMeanFieldVariance (ρ : WassersteinOverWasserstein E)
    (μBar : TauCeti.WassersteinSpace 2 E) : ℝ :=
  populationFrechetEnergy ρ μBar

/-- Definitional equation for `otMeanFieldVariance`. -/
theorem otMeanFieldVariance_def (ρ : WassersteinOverWasserstein E)
    (μBar : TauCeti.WassersteinSpace 2 E) :
    otMeanFieldVariance ρ μBar =
      (1 / 2 : ℝ) * ∫ μ, dist μ μBar ^ 2 ∂((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)) := rfl

/-- `otMeanFieldVariance` is nonnegative. -/
theorem otMeanFieldVariance_nonneg (ρ : WassersteinOverWasserstein E)
    (μBar : TauCeti.WassersteinSpace 2 E) :
    0 ≤ otMeanFieldVariance ρ μBar :=
  populationFrechetEnergy_nonneg ρ μBar

/-- Choice-free minimal mean-field variance
$\mathcal{V}(\rho) = \inf_{\nu \in \mathcal{P}_2(E)} F_\rho(\nu)$. -/
def otMeanFieldMinVariance (ρ : WassersteinOverWasserstein E) : ℝ :=
  sInf (populationFrechetEnergy ρ '' Set.univ)

/-- At any global minimizer `μBar` of `populationFrechetEnergy ρ`, `otMeanFieldMinVariance ρ`
equals `otMeanFieldVariance ρ μBar`. -/
theorem otMeanFieldMinVariance_eq_of_isMinOn {ρ : WassersteinOverWasserstein E}
    {μBar : TauCeti.WassersteinSpace 2 E}
    (hμBar : IsMinOn (populationFrechetEnergy ρ) Set.univ μBar) :
    otMeanFieldMinVariance ρ = otMeanFieldVariance ρ μBar := by
  refine IsLeast.csInf_eq ⟨⟨μBar, Set.mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨ν, -, rfl⟩
  exact hμBar (Set.mem_univ ν)

/-- `otMeanFieldMinVariance ρ` is bounded above by `populationFrechetEnergy ρ ν` for every `ν`. -/
theorem otMeanFieldMinVariance_le (ρ : WassersteinOverWasserstein E)
    (ν : TauCeti.WassersteinSpace 2 E) :
    otMeanFieldMinVariance ρ ≤ populationFrechetEnergy ρ ν := by
  obtain ⟨μBar, hμBar⟩ := exists_isMinOn_populationFrechetEnergy ρ
  rw [otMeanFieldMinVariance_eq_of_isMinOn hμBar]
  exact hμBar (Set.mem_univ ν)

/-- `otMeanFieldMinVariance ρ` is nonnegative. -/
theorem otMeanFieldMinVariance_nonneg (ρ : WassersteinOverWasserstein E) :
    0 ≤ otMeanFieldMinVariance ρ := by
  obtain ⟨μBar, hμBar⟩ := exists_isMinOn_populationFrechetEnergy ρ
  rw [otMeanFieldMinVariance_eq_of_isMinOn hμBar]
  exact otMeanFieldVariance_nonneg ρ μBar

/-- A Dirac mass $\delta_{\bar{\mu}}$ in $\mathcal{P}_2(\mathcal{P}_2(E))$ has minimal variance
equal to `0`. -/
theorem otMeanFieldMinVariance_diracWassersteinLaw (μBar : TauCeti.WassersteinSpace 2 E) :
    otMeanFieldMinVariance (MeasureTheory.diracWassersteinLaw 2 μBar) = 0 := by
  have hle : otMeanFieldMinVariance (MeasureTheory.diracWassersteinLaw 2 μBar) ≤ 0 := by
    calc otMeanFieldMinVariance (MeasureTheory.diracWassersteinLaw 2 μBar)
        ≤ populationFrechetEnergy (MeasureTheory.diracWassersteinLaw 2 μBar) μBar :=
          otMeanFieldMinVariance_le (MeasureTheory.diracWassersteinLaw 2 μBar) μBar
      _ = 0 := by
          rw [populationFrechetEnergy_def, MeasureTheory.diracWassersteinLaw_toMeasure,
            integral_dirac]
          simp
  exact le_antisymm hle (otMeanFieldMinVariance_nonneg _)

end GeneralBarycenter

section UniquenessAC

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Uniqueness under positive Haar-AC mass**: if `ρ` assigns nonzero outer measure to the set of
Lebesgue-absolutely continuous laws in $\mathcal{P}_2(E)$, then its population barycenter is
unique. -/
theorem subsingleton_isMinOn_populationFrechetEnergy_of_pos_ac
    (ρ : WassersteinOverWasserstein E)
    (hρ : ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
      Measure (TauCeti.WassersteinSpace 2 E))
      {μ : TauCeti.WassersteinSpace 2 E |
        ((μ : ProbabilityMeasure E) : Measure E) ≪ volume} ≠ 0) :
    {μBar : TauCeti.WassersteinSpace 2 E |
      IsMinOn (populationFrechetEnergy ρ) Set.univ μBar}.Subsingleton := by
  intro ν₁ hν₁ ν₂ hν₂
  have hsub := TauCeti.WassersteinSpace.subsingleton_frechetBarycenters_two (ρ := volume) hρ
  exact hsub
    (TauCeti.mem_frechetBarycenters.2
      ((isMinOn_populationFrechetEnergy_iff_isFrechetBarycenter ρ ν₁).1 hν₁))
    (TauCeti.mem_frechetBarycenters.2
      ((isMinOn_populationFrechetEnergy_iff_isFrechetBarycenter ρ ν₂).1 hν₂))

/-- **Uniqueness under Assumption 2**: if $\rho$-almost every particle law $\mu$ is absolutely
continuous with respect to Lebesgue measure `volume`, then `populationFrechetEnergy ρ` has at most
one global minimizer. -/
theorem subsingleton_isMinOn_populationFrechetEnergy_of_ae_ac
    (ρ : WassersteinOverWasserstein E)
    (hρ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) :
    {μBar : TauCeti.WassersteinSpace 2 E |
      IsMinOn (populationFrechetEnergy ρ) Set.univ μBar}.Subsingleton := by
  set P : Measure (TauCeti.WassersteinSpace 2 E) :=
    ((ρ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
      Measure (TauCeti.WassersteinSpace 2 E))
  set S : Set (TauCeti.WassersteinSpace 2 E) :=
    {μ : TauCeti.WassersteinSpace 2 E | ((μ : ProbabilityMeasure E) : Measure E) ≪ volume}
  have hcompl : P Sᶜ = 0 := ae_iff.1 hρ
  have hpos : P S ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ≥0∞) ≤ P S + P Sᶜ := by
      rw [← measure_univ (μ := P), ← union_compl_self S]
      exact measure_union_le S Sᶜ
    rw [h0, hcompl, add_zero] at h1
    exact not_lt_of_ge h1 zero_lt_one
  exact subsingleton_isMinOn_populationFrechetEnergy_of_pos_ac ρ hpos

/-- Existence and uniqueness of the population barycenter under Assumption 2. -/
theorem existsUnique_isMinOn_populationFrechetEnergy_of_ae_ac
    (ρ : WassersteinOverWasserstein E)
    (hρ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) :
    ∃! μBar : TauCeti.WassersteinSpace 2 E,
      IsMinOn (populationFrechetEnergy ρ) Set.univ μBar := by
  obtain ⟨μBar, hμBar⟩ := exists_isMinOn_populationFrechetEnergy ρ
  exact ⟨μBar, hμBar, fun ν hν ↦
    subsingleton_isMinOn_populationFrechetEnergy_of_ae_ac ρ hρ hν hμBar⟩

end UniquenessAC

end PopulationBarycenter

end Papers.arxiv_2511_21466
