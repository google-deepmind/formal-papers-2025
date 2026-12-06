module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyue Cheng, Yalu Feng, "Concentration and
   relevant properties of Finsler metric measure manifolds", arXiv:2512.00703,
   https://arxiv.org/abs/2512.00703v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.WeightedRicci
public import Papers.arxiv_2512_00703.FinslerIsoperimetricProfile
public import Papers.arxiv_2512_00703.ObservableDiameter
import PaperLib.Geometry.Finsler.ComparisonPillars
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Bakry–Ledoux Isoperimetric Comparison, Normal Concentration, and Observable Diameter

This module formalizes the Bakry–Ledoux Gaussian lower bound for the Finsler isoperimetric profile
`I_𝔪` on compact connected smooth Finsler metric measure manifolds `(M, F, 𝔪)` with `𝔪(M) = 1` and
positive weighted Ricci curvature `Ric_∞ ≥ K > 0`, deduces Gaussian tail bounds for the
concentration function `α_{(M, F, 𝔪)}` and normal concentration with constants `(1 / 2, K / 2)`,
derives the resulting upper bound `2 √((2 / K) log (1 / ε))` on the observable diameter for
`0 < ε < 1`, and instantiates every result unconditionally on the round unit `2`-sphere `S² ⊂ ℝ³`.

## Axiom disclosure

The manifold comparison results (`finslerIsoperimetricProfile_ge_sqrt_mul_gaussian`,
`finsler_concentrationFunction_le_one_sub_scaledGaussianCDF`,
`finsler_hasNormalConcentrationWith_of_ricciInfty_pos`,
`finsler_hasNormalConcentration_of_ricciInfty_pos`,
`finsler_observableEDiam_le_of_ricciInfty_pos`, `finsler_observableDiam_le_of_ricciInfty_pos`, and
their `S²` specializations) depend on the external comparison corollary
`PaperLib.FinslerGeometry.ohta_bakry_ledoux_isoperimetric` (deduced from the megatheorem
`PaperLib.FinslerGeometry.ohta_needle_decomposition`, S. Ohta, *Comparison Finsler Geometry*,
Springer, 2021, Theorems 14.8 and 15.1; *Comm. Anal. Geom.* 30 (2022), 2347–2387, Theorem 1.1) in
addition to standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All Gaussian
rescaled-quantile identities in Section 1 hold under standard Lean axioms alone.

## Main declarations & source correspondence (`arXiv:2512.00703v1`)

* `scaledGaussianQuantile`, `gaussianIsoperimetricProfile_eq_exp_div_sqrt`,
  `deriv_scaledGaussianCDF_comp_quantile` — rescaled Gaussian quantile `ϕ⁻¹(u) = φ⁻¹(u) / √K` and
  density identities (§5.2, lines 664 and 672–676).
* `finslerIsoperimetricProfile_ge_sqrt_mul_gaussian`,
  `finslerIsoperimetricProfile_measureReal_ge_sqrt_mul_gaussian`,
  `finslerIsoperimetricProfile_ge_sqrt_mul_gaussian_with_density` — Lemma 5.3 (`\label{O-iso}`,
  §5.2, lines 659–665).
* `finsler_concentrationFunction_le_one_sub_scaledGaussianCDF`,
  `finsler_hasNormalConcentrationWith_of_ricciInfty_pos`,
  `finsler_hasNormalConcentration_of_ricciInfty_pos` — Theorem 5.4 (`\label{iso-nor}`, §5.2,
  lines 668–681).
* `finsler_observableEDiam_le_of_ricciInfty_pos`,
  `finsler_observableDiam_le_of_ricciInfty_pos` — Corollary 5.5 (§5.2, lines 684–689).
* `unitTwoSphere`, `unitTwoSphere_hasNormalConcentrationWith`,
  `unitTwoSphere_observableDiam_le` — unconditional intended-domain instantiation on `(S², g, 𝔪)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00703

open Set MeasureTheory Metric Module FinslerGeometry
open scoped ContDiff ENNReal Manifold

/-! ### 1. Curvature-rescaled Gaussian quantile and density identities -/

/-- Curvature-rescaled Gaussian quantile function `ϕ_K⁻¹(u) = Φ⁻¹(u) / √K`, inverse to
`scaledGaussianCDF K` on `(0, 1)` when `0 < K`. -/
noncomputable def scaledGaussianQuantile (K u : ℝ) : ℝ :=
  gaussianQuantile u / Real.sqrt K

theorem scaledGaussianQuantile_def (K : ℝ) :
    scaledGaussianQuantile K = fun u ↦ gaussianQuantile u / Real.sqrt K := by
  rfl

@[simp, grind =]
theorem scaledGaussianQuantile_apply (K u : ℝ) :
    scaledGaussianQuantile K u = gaussianQuantile u / Real.sqrt K := by
  rfl

/-- At the median `u = 1 / 2`, `scaledGaussianQuantile K (1 / 2) = 0` for every `K : ℝ`. -/
theorem scaledGaussianQuantile_half (K : ℝ) :
    scaledGaussianQuantile K (1 / 2) = 0 := by
  rw [scaledGaussianQuantile_apply, gaussianQuantile_half, zero_div]

/-- For `0 < K`, `scaledGaussianCDF K` is differentiable on `ℝ`. -/
theorem differentiable_scaledGaussianCDF {K : ℝ} (hK : 0 < K) :
    Differentiable ℝ (scaledGaussianCDF K) :=
  fun t ↦ (hasDerivAt_scaledGaussianCDF hK t).differentiableAt

/-- For `0 < K`, the derivative of `scaledGaussianCDF K` is strictly positive on `ℝ`. -/
theorem deriv_scaledGaussianCDF_pos {K : ℝ} (hK : 0 < K) (t : ℝ) :
    0 < deriv (scaledGaussianCDF K) t := by
  rw [deriv_scaledGaussianCDF hK t]
  positivity

/-- For all `K, t : ℝ`, `scaledGaussianCDF K t` lies in the open unit interval `(0, 1)`. -/
theorem scaledGaussianCDF_mem_Ioo (K t : ℝ) :
    scaledGaussianCDF K t ∈ Ioo (0 : ℝ) 1 := by
  rw [scaledGaussianCDF_apply]
  exact gaussianCDF_mem_Ioo (Real.sqrt K * t)

/-- Right-inverse identity `scaledGaussianCDF K (scaledGaussianQuantile K u) = u` for `0 < K` and
`u ∈ (0, 1)`. -/
theorem scaledGaussianCDF_scaledGaussianQuantile {K u : ℝ} (hK : 0 < K)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    scaledGaussianCDF K (scaledGaussianQuantile K u) = u := by
  rw [scaledGaussianCDF_apply, scaledGaussianQuantile_apply,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hK).ne', gaussianCDF_gaussianQuantile hu]

/-- Left-inverse identity `scaledGaussianQuantile K (scaledGaussianCDF K t) = t` for `0 < K` and
all `t : ℝ`. -/
theorem scaledGaussianQuantile_scaledGaussianCDF {K : ℝ} (hK : 0 < K) (t : ℝ) :
    scaledGaussianQuantile K (scaledGaussianCDF K t) = t := by
  rw [scaledGaussianQuantile_apply, scaledGaussianCDF_apply, gaussianQuantile_gaussianCDF,
    mul_div_cancel_left₀ t (Real.sqrt_pos.mpr hK).ne']

/-- Explicit Gaussian density representation of `gaussianIsoperimetricProfile u` for `0 < K` and
`u ∈ (0, 1)` in terms of the rescaled quantile `t = gaussianQuantile u / √K`:
`I(u) = (1 / √(2π)) * exp(-K * t² / 2)`. -/
theorem gaussianIsoperimetricProfile_eq_exp_div_sqrt {K u : ℝ} (hK : 0 < K)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    gaussianIsoperimetricProfile u =
      (1 / Real.sqrt (2 * Real.pi)) *
        Real.exp (-K * (gaussianQuantile u / Real.sqrt K) ^ 2 / 2) := by
  rw [gaussianIsoperimetricProfile_of_mem_Ioo hu]
  congr 2
  rw [div_pow, Real.sq_sqrt hK.le]
  field_simp [hK.ne']

/-- Composite derivative identity
`deriv (scaledGaussianCDF K) (scaledGaussianQuantile K u) = √K * I(u)` for `0 < K` and
`u ∈ (0, 1)`. -/
theorem deriv_scaledGaussianCDF_comp_quantile {K u : ℝ} (hK : 0 < K)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (scaledGaussianCDF K) (scaledGaussianQuantile K u) =
      Real.sqrt K * gaussianIsoperimetricProfile u := by
  rw [deriv_scaledGaussianCDF hK, scaledGaussianQuantile_apply,
    gaussianIsoperimetricProfile_eq_exp_div_sqrt hK hu, Real.sqrt_div hK.le]
  ring

/-! ### 2. Bakry–Ledoux profile comparison, normal concentration, and observable diameter -/

section BakryLedouxManifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- On a compact connected smooth Finsler probability manifold `(M, F, 𝔪)` satisfying
`Ric_∞ ≥ K > 0`, the Finsler isoperimetric profile satisfies
`√K * I_γ(u) ≤ I_𝔪(u)` for every `u : ℝ`. -/
theorem finslerIsoperimetricProfile_ge_sqrt_mul_gaussian
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K) (u : ℝ) :
    ENNReal.ofReal (Real.sqrt K * gaussianIsoperimetricProfile u) ≤
      finslerIsoperimetricProfile n F 𝔪 u := by
  rw [finslerIsoperimetricProfile_eq_iInf hF]
  refine le_iInf fun E ↦ le_iInf fun hE ↦ le_iInf fun hEu ↦ ?_
  rw [← hEu]
  exact le_min
    (PaperLib.FinslerGeometry.ohta_bakry_ledoux_isoperimetric_of_compact n hF h𝔪 hK hRic hE)
    (PaperLib.FinslerGeometry.ohta_bakry_ledoux_backward_isoperimetric_of_compact
      n hF h𝔪 hK hRic hE)

/-- Set-indexed Bakry–Ledoux lower bound for `finslerIsoperimetricProfile`: for every subset
`E ⊆ M` on a compact connected smooth Finsler probability manifold with `Ric_∞ ≥ K > 0`,
`√K * I_γ(𝔪.real E) ≤ I_𝔪(𝔪.real E)`. -/
theorem finslerIsoperimetricProfile_measureReal_ge_sqrt_mul_gaussian
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K) (E : Set M) :
    ENNReal.ofReal (Real.sqrt K * gaussianIsoperimetricProfile (𝔪.real E)) ≤
      finslerIsoperimetricProfile n F 𝔪 (𝔪.real E) :=
  finslerIsoperimetricProfile_ge_sqrt_mul_gaussian hF h𝔪 hK hRic (𝔪.real E)

/-- Combined Bakry–Ledoux profile inequality and explicit rescaled-quantile Gaussian density
representation at `t = Φ⁻¹(𝔪.real E) / √K` when `𝔪.real E ∈ (0, 1)`. -/
theorem finslerIsoperimetricProfile_ge_sqrt_mul_gaussian_with_density
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K) (E : Set M) :
    ENNReal.ofReal (Real.sqrt K * gaussianIsoperimetricProfile (𝔪.real E)) ≤
      finslerIsoperimetricProfile n F 𝔪 (𝔪.real E) ∧
      (𝔪.real E ∈ Ioo (0 : ℝ) 1 →
        gaussianIsoperimetricProfile (𝔪.real E) =
          (1 / Real.sqrt (2 * Real.pi)) *
            Real.exp (-K * (gaussianQuantile (𝔪.real E) / Real.sqrt K) ^ 2 / 2)) :=
  ⟨finslerIsoperimetricProfile_measureReal_ge_sqrt_mul_gaussian hF h𝔪 hK hRic E,
    gaussianIsoperimetricProfile_eq_exp_div_sqrt hK⟩

/-- Gaussian tail upper bound on the concentration function of a compact connected smooth Finsler
probability manifold with `Ric_∞ ≥ K > 0`: for every `r > 0`,
`α_{(M, F, 𝔪)}(r) ≤ 1 - Φ(√K * r)`. -/
theorem finsler_concentrationFunction_le_one_sub_scaledGaussianCDF
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    {r : ℝ} (hr : 0 < r) :
    concentrationFunction (finslerDist n F) 𝔪 r ≤ 1 - scaledGaussianCDF K r := by
  have h := finsler_concentrationFunction_le_of_isoperimetricProfile hF
    (differentiable_scaledGaussianCDF hK) (strictMono_scaledGaussianCDF hK)
    (deriv_scaledGaussianCDF_pos hK) (scaledGaussianCDF_mem_Ioo K)
    (fun _ hu ↦ scaledGaussianCDF_scaledGaussianQuantile hK hu)
    (fun u hu ↦ by
      rw [deriv_scaledGaussianCDF_comp_quantile hK hu]
      refine le_iInf fun E ↦ le_iInf fun hE ↦ le_iInf fun hEu ↦ ?_
      rw [← hEu]
      exact PaperLib.FinslerGeometry.ohta_bakry_ledoux_isoperimetric_of_compact
        n hF h𝔪 hK hRic hE)
    (fun u hu ↦ by
      rw [deriv_scaledGaussianCDF_comp_quantile hK hu]
      refine le_iInf fun E ↦ le_iInf fun hE ↦ le_iInf fun hEu ↦ ?_
      rw [← hEu]
      exact PaperLib.FinslerGeometry.ohta_bakry_ledoux_backward_isoperimetric_of_compact
        n hF h𝔪 hK hRic hE) hr
  rwa [scaledGaussianQuantile_half K, zero_add] at h

/-- Quantitative normal concentration on a compact connected smooth Finsler probability manifold
with `Ric_∞ ≥ K > 0`: `α_{(M, F, 𝔪)}(r) ≤ (1 / 2) * exp(-(K / 2) * r²)` for all `r > 0`. -/
theorem finsler_hasNormalConcentrationWith_of_ricciInfty_pos
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K) :
    HasNormalConcentrationWith (finslerDist n F) 𝔪 (1 / 2) (K / 2) := by
  refine hasNormalConcentrationWith_iff.mpr ⟨by norm_num, half_pos hK, fun r hr ↦ ?_⟩
  refine (finsler_concentrationFunction_le_one_sub_scaledGaussianCDF hF h𝔪 hK hRic hr).trans ?_
  refine (one_sub_scaledGaussianCDF_le_half_mul_exp hK.le hr.le).trans_eq ?_
  congr 2
  ring

/-- Every compact connected smooth Finsler probability manifold satisfying `Ric_∞ ≥ K > 0` has
normal concentration. -/
theorem finsler_hasNormalConcentration_of_ricciInfty_pos
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K) :
    HasNormalConcentration (finslerDist n F) 𝔪 :=
  (finsler_hasNormalConcentrationWith_of_ricciInfty_pos hF h𝔪 hK hRic).hasNormalConcentration

/-- Extended observable-diameter upper bound on a compact connected smooth Finsler probability
manifold with `Ric_∞ ≥ K > 0`: for `0 < ε < 1`,
`observableEDiam (finslerDist n F) 𝔪 ε ≤ ENNReal.ofReal (2 * √((2 / K) * log (1 / ε)))`. -/
theorem finsler_observableEDiam_le_of_ricciInfty_pos
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    observableEDiam (finslerDist n F) 𝔪 ε ≤
      ENNReal.ofReal (2 * Real.sqrt ((2 / K) * Real.log (1 / ε))) := by
  have hX : IsIrreversibleMetricMeasureSpace (finslerDist n F) 𝔪 :=
    finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪
  have hconc := finsler_hasNormalConcentrationWith_of_ricciInfty_pos hF h𝔪 hK hRic
  have hrad_pos : 0 < (2 / K) * Real.log (1 / ε) :=
    mul_pos (div_pos zero_lt_two hK) (Real.log_pos (one_lt_one_div hε₀ hε₁))
  let r₀ : ℝ := Real.sqrt ((2 / K) * Real.log (1 / ε))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hrad_pos
  have hα : concentrationFunction (finslerDist n F) 𝔪 r₀ ≤ ε / 2 := by
    refine (hconc.bound hr₀_pos).trans_eq ?_
    have hexp : -(K / 2) * r₀ ^ 2 = Real.log ε := by
      dsimp [r₀]
      rw [Real.sq_sqrt hrad_pos.le, one_div, Real.log_inv]
      field_simp [hK.ne']
    rw [hexp, Real.exp_log hε₀]
    ring
  calc
    observableEDiam (finslerDist n F) 𝔪 ε ≤
        2 * concentrationEInv (finslerDist n F) 𝔪 (ε / 2) :=
      observableEDiam_le_two_mul_concentrationEInv hX ε
    _ ≤ 2 * ENNReal.ofReal r₀ :=
      mul_le_mul_of_nonneg_left (concentrationEInv_le hr₀_pos hα) zero_le
    _ = ENNReal.ofReal (2 * r₀) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- Real-valued observable-diameter upper bound on a compact connected smooth Finsler probability
manifold with `Ric_∞ ≥ K > 0`: for `0 < ε < 1`,
`\mathrm{ObsDiam}_{\mathfrak{m}}(M; \varepsilon) \le 2 \sqrt{(2 / K) \log (1 / \varepsilon)}`. -/
theorem finsler_observableDiam_le_of_ricciInfty_pos
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    observableDiam (finslerDist n F) 𝔪 ε ≤
      2 * Real.sqrt ((2 / K) * Real.log (1 / ε)) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (finsler_observableEDiam_le_of_ricciInfty_pos hF h𝔪 hK hRic hε₀ hε₁)
  rw [observableDiam_def]
  rwa [ENNReal.toReal_ofReal (mul_nonneg zero_le_two (Real.sqrt_nonneg _))] at h

/-- Direct deduction from `observableDiam_le_of_hasNormalConcentrationWith_of_half_le` yielding
both strict positivity of the radicand `(2 / K) * log (1 / ε)` and the observable-diameter bound
for `0 < ε < 1`. -/
theorem finsler_radicand_pos_and_observableDiam_le_of_ricciInfty_pos
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 < (2 / K) * Real.log (1 / ε) ∧
      observableDiam (finslerDist n F) 𝔪 ε ≤
        2 * Real.sqrt ((2 / K) * Real.log (1 / ε)) := by
  have h := observableDiam_le_of_hasNormalConcentrationWith_of_half_le
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪)
    (finsler_hasNormalConcentrationWith_of_ricciInfty_pos hF h𝔪 hK hRic) hε₀ hε₁ le_rfl
  have h1 : (1 : ℝ) / (K / 2) = 2 / K := by field_simp
  have h2 : (2 : ℝ) * (1 / 2) / ε = 1 / ε := by ring
  rwa [h1, h2] at h

end BakryLedouxManifold

/-! ### 3. Unconditional intended-domain instantiation on the round 2-sphere `S²` -/

section UnitTwoSphere
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Round unit `2`-sphere `S² = {x ∈ ℝ³ | ‖x‖ = 1}` as a `2`-dimensional smooth manifold. -/
abbrev unitTwoSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private local instance instConnectedSpaceUnitTwoSphere : ConnectedSpace unitTwoSphere := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)

private local instance instIsProbUnitTwoSphere :
    IsProbabilityMeasure (normalizedRiemannianVolume 2 unitTwoSphere) :=
  isProbabilityMeasure_normalizedRiemannianVolume

/-- The round unit `2`-sphere `S²` equipped with `riemannianFinsler 2` and normalized Riemannian
probability volume satisfies `Ric_∞ ≥ 1`. -/
theorem unitTwoSphere_hasWeightedRicciInftyLowerBound_one :
    HasWeightedRicciInftyLowerBound 2 (riemannianFinsler 2 (M := unitTwoSphere))
      (normalizedRiemannianVolume 2 unitTwoSphere) 1 :=
  (hasWeightedRicciInftyLowerBound_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).mono
    (by norm_num)

/-- Unconditional Bakry–Ledoux isoperimetric profile lower bound on the round `2`-sphere `S²`:
`I_γ(u) ≤ I_𝔪(u)` for all `u : ℝ`. -/
theorem unitTwoSphere_finslerIsoperimetricProfile_ge_gaussian (u : ℝ) :
    ENNReal.ofReal (gaussianIsoperimetricProfile u) ≤
      finslerIsoperimetricProfile 2 (riemannianFinsler 2)
        (normalizedRiemannianVolume 2 unitTwoSphere) u := by
  simpa using finslerIsoperimetricProfile_ge_sqrt_mul_gaussian
    (M := unitTwoSphere) isFinslerStructure_riemannianFinsler
    isSmoothPositiveMeasure_normalizedRiemannianVolume zero_lt_one
    unitTwoSphere_hasWeightedRicciInftyLowerBound_one u

/-- Unconditional Gaussian tail bound `α_{S²}(r) ≤ 1 - Φ(r)` (`0 < r`) on the round `2`-sphere. -/
theorem unitTwoSphere_concentrationFunction_le_one_sub_gaussianCDF {r : ℝ} (hr : 0 < r) :
    concentrationFunction (finslerDist 2 (riemannianFinsler 2))
        (normalizedRiemannianVolume 2 unitTwoSphere) r ≤
      1 - gaussianCDF r := by
  have h := finsler_concentrationFunction_le_one_sub_scaledGaussianCDF
    (M := unitTwoSphere) isFinslerStructure_riemannianFinsler
    isSmoothPositiveMeasure_normalizedRiemannianVolume zero_lt_one
    unitTwoSphere_hasWeightedRicciInftyLowerBound_one hr
  rwa [scaledGaussianCDF_apply, Real.sqrt_one, one_mul] at h

/-- Unconditional normal concentration on the round `2`-sphere `S²` with constants
`(C, c) = (1 / 2, 1 / 2)`. -/
theorem unitTwoSphere_hasNormalConcentrationWith :
    HasNormalConcentrationWith (finslerDist 2 (riemannianFinsler 2))
      (normalizedRiemannianVolume 2 unitTwoSphere) (1 / 2) (1 / 2) := by
  simpa using finsler_hasNormalConcentrationWith_of_ricciInfty_pos
    (M := unitTwoSphere) isFinslerStructure_riemannianFinsler
    isSmoothPositiveMeasure_normalizedRiemannianVolume zero_lt_one
    unitTwoSphere_hasWeightedRicciInftyLowerBound_one

/-- The round `2`-sphere `S²` satisfies `HasNormalConcentration`. -/
theorem unitTwoSphere_hasNormalConcentration :
    HasNormalConcentration (finslerDist 2 (riemannianFinsler 2))
      (normalizedRiemannianVolume 2 unitTwoSphere) :=
  unitTwoSphere_hasNormalConcentrationWith.hasNormalConcentration

/-- Unconditional observable-diameter bound `ObsDiam(S²; ε) ≤ 2 √(2 log (1 / ε))` for all
`0 < ε < 1` on the round `2`-sphere `S²`. -/
theorem unitTwoSphere_observableDiam_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    observableDiam (finslerDist 2 (riemannianFinsler 2))
        (normalizedRiemannianVolume 2 unitTwoSphere) ε ≤
      2 * Real.sqrt (2 * Real.log (1 / ε)) := by
  simpa using finsler_observableDiam_le_of_ricciInfty_pos
    (M := unitTwoSphere) isFinslerStructure_riemannianFinsler
    isSmoothPositiveMeasure_normalizedRiemannianVolume zero_lt_one
    unitTwoSphere_hasWeightedRicciInftyLowerBound_one hε₀ hε₁

end UnitTwoSphere

end Papers.arxiv_2512_00703
