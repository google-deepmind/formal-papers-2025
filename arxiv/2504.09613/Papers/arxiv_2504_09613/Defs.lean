module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Symanzik
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Euclidean Feynman Integrals, Mass-Momentum Spanning Subgraphs, and Hepp Bounds

Formalizes Sections 1, 2.1, and 2.2 of `feynsamp.tex`
(`arXiv:2504.09613v2`) under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2504.09613».propagator`, `Papers.«arxiv-2504.09613».feynmanIntegrand`,
  `Papers.«arxiv-2504.09613».feynmanIntegral`, `Papers.«arxiv-2504.09613».feynmanIntegralENNReal`,
  `Papers.«arxiv-2504.09613».feynmanNormConst`, `Papers.«arxiv-2504.09613».feynmanMeasure`.
- `Papers.«arxiv-2504.09613».IsMassMomentumSpanning`,
  `Papers.«arxiv-2504.09613».IsScalelessCograph`,
  `Papers.«arxiv-2504.09613».isMassMomentumSpanning_iff_isScalelessCograph`,
  `Papers.«arxiv-2504.09613».deltaMM`.
- `Papers.«arxiv-2504.09613».loopCount`, `Papers.«arxiv-2504.09613».superficialDeg`,
  `Papers.«arxiv-2504.09613».genDeg`, `Papers.«arxiv-2504.09613».literalSourceOmega0`,
  `Papers.«arxiv-2504.09613».exists_literalSourceOmega0_ne_superficialDeg`.
- `Papers.«arxiv-2504.09613».heppBoundFinset`, `Papers.«arxiv-2504.09613».heppBound`,
  `Papers.«arxiv-2504.09613».feynmanPrefactor`, `Papers.«arxiv-2504.09613».card_finset_edgeSet`,
  `Papers.«arxiv-2504.09613».sum_card_finset_edgeSet`.

## Source correspondence

- Section 1 (`feynsamp.tex:68-75`, Eqs. (1)-(3)) and Section 2.1 (`feynsamp.tex:106`, Eq. (5)):
  propagators, Feynman integrals, and normalized Feynman probability measure.
- Section 2.2 (`feynsamp.tex:123-140`, Eqs. (8)-(10)): mass-momentum spanning subgraphs,
  loop counts, `ω₀`, `ω(γ)`, recursive Hepp bound `J(γ)`, `Z_G`, and complexity counts.

## Implementation notes

- Erratum 1 (`feynsamp.tex:129`, `arXiv:2504.09613v2`): line 129 prints
  `ω₀ = ∑_{e ∈ γ} ν_e - D L_G / 2` with `e ∈ γ` instead of `e ∈ E(G)` (making `ω₀` vary
  with `γ`). The literal formula `literalSourceOmega0` is refuted against `superficialDeg` in
  `exists_literalSourceOmega0_ne_superficialDeg`.
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory
open scoped Graph ENNReal

/-! ### 1. Euclidean Propagators, Feynman Integrals, and Feynman Measure -/

section FeynmanMeasure

/-- Euclidean propagator `D_e(k) = ‖∑ ℓ, M e ℓ • k ℓ + p e‖² + m_e²`. -/
noncomputable def propagator {ι E : Type*} [Fintype ι] {D : ℕ} (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (e : E)
    (k : ι → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖∑ ℓ : ι, M e ℓ • k ℓ + p e‖ ^ 2 + (m e) ^ 2

/-- Unfolding characterization of `propagator`. -/
theorem propagator_def {ι E : Type*} [Fintype ι] {D : ℕ} (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (e : E) :
    propagator M p m e = fun k ↦ ‖∑ ℓ : ι, M e ℓ • k ℓ + p e‖ ^ 2 + (m e) ^ 2 := by
  funext k; rw [propagator]

/-- Pointwise evaluation of `propagator`. -/
@[simp]
theorem propagator_apply {ι E : Type*} [Fintype ι] {D : ℕ} (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (e : E)
    (k : ι → EuclideanSpace ℝ (Fin D)) :
    propagator M p m e k = ‖∑ ℓ : ι, M e ℓ • k ℓ + p e‖ ^ 2 + (m e) ^ 2 := by rw [propagator_def]

/-- Every Euclidean propagator is nonnegative. -/
theorem propagator_nonneg {ι E : Type*} [Fintype ι] {D : ℕ} (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (e : E)
    (k : ι → EuclideanSpace ℝ (Fin D)) : 0 ≤ propagator M p m e k := by
  rw [propagator_apply]; positivity

/-- A massive Euclidean propagator (`m e ≠ 0`) is strictly positive everywhere. -/
theorem propagator_pos_of_mass_ne_zero {ι E : Type*} [Fintype ι] {D : ℕ} (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) {m : E → ℝ} {e : E} (hm : m e ≠ 0)
    (k : ι → EuclideanSpace ℝ (Fin D)) : 0 < propagator M p m e k := by
  rw [propagator_apply]; positivity

/-- Every Euclidean propagator is continuous in the loop momenta. -/
theorem continuous_propagator {ι E : Type*} [Fintype ι] {D : ℕ} (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (e : E) :
    Continuous (propagator M p m e) := by
  rw [propagator_def]
  exact (((continuous_finsetSum Finset.univ fun ℓ _ ↦
    (continuous_apply ℓ).const_smul (M e ℓ)).add continuous_const).norm.pow 2).add
    continuous_const

/-- Every Euclidean propagator is measurable in the loop momenta. -/
theorem measurable_propagator {ι E : Type*} [Fintype ι] {D : ℕ} (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (e : E) :
    Measurable (propagator M p m e) := (continuous_propagator M p m e).measurable

/-- The weighted Feynman integrand `(∏ e, D_e(k)^{ν_e})⁻¹`. -/
noncomputable def feynmanIntegrand {ι E : Type*} [Fintype ι] [Fintype E] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (k : ι → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∏ e : E, (propagator M p m e k) ^ (ν e))⁻¹

/-- Unfolding characterization of `feynmanIntegrand`. -/
theorem feynmanIntegrand_def {ι E : Type*} [Fintype ι] [Fintype E] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ) :
    feynmanIntegrand M p m ν = fun k ↦ (∏ e : E, (propagator M p m e k) ^ (ν e))⁻¹ := by
  funext k; rw [feynmanIntegrand]

/-- Pointwise evaluation of `feynmanIntegrand`. -/
@[simp]
theorem feynmanIntegrand_apply {ι E : Type*} [Fintype ι] [Fintype E] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (k : ι → EuclideanSpace ℝ (Fin D)) :
    feynmanIntegrand M p m ν k = (∏ e : E, (propagator M p m e k) ^ (ν e))⁻¹ := by
  rw [feynmanIntegrand_def]

/-- The Feynman integrand is everywhere nonnegative. -/
theorem feynmanIntegrand_nonneg {ι E : Type*} [Fintype ι] [Fintype E] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (k : ι → EuclideanSpace ℝ (Fin D)) : 0 ≤ feynmanIntegrand M p m ν k := by
  rw [feynmanIntegrand_apply]
  exact inv_nonneg.mpr <| Finset.prod_nonneg fun e _ ↦
    Real.rpow_nonneg (propagator_nonneg M p m e k) (ν e)

/-- The Feynman integrand is measurable. -/
theorem measurable_feynmanIntegrand {ι E : Type*} [Fintype ι] [Fintype E] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ) :
    Measurable (feynmanIntegrand M p m ν) := by
  rw [feynmanIntegrand_def]
  exact Measurable.inv <| Finset.measurable_prod Finset.univ fun e _ ↦
    (measurable_propagator M p m e).pow_const (ν e)

/-- Normalized Euclidean Feynman integral `π^{-(DL)/2} ∫ f(k) / ∏_e D_e(k)^{ν_e} d^D k`. -/
noncomputable def feynmanIntegral (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ) : ℝ :=
  Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)) *
    ∫ k : ι → EuclideanSpace ℝ (Fin D),
      f k * feynmanIntegrand M p m ν k ∂(Measure.pi fun _ ↦ volume)

/-- Unfolding characterization of `feynmanIntegral`. -/
theorem feynmanIntegral_def (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ) :
    feynmanIntegral D M p m ν f = Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)) *
      ∫ k : ι → EuclideanSpace ℝ (Fin D),
        f k * feynmanIntegrand M p m ν k ∂(Measure.pi fun _ ↦ volume) := by rw [feynmanIntegral]

/-- Rewrites the `π^{-(DL)/2}` prefactor of `feynmanIntegral` as `(π^{D/2})⁻¹ ^ L`. -/
theorem feynmanIntegral_eq_inv_pi_pow (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ) :
    feynmanIntegral D M p m ν f = (Real.pi ^ ((D : ℝ) / 2))⁻¹ ^ Fintype.card ι *
      ∫ k : ι → EuclideanSpace ℝ (Fin D),
        f k * feynmanIntegrand M p m ν k ∂(Measure.pi fun _ ↦ volume) := by
  rw [feynmanIntegral_def]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hexp : -((D * Fintype.card ι : ℝ) / 2) = -(((D : ℝ) / 2) * (Fintype.card ι : ℝ)) := by ring
  rw [hexp, Real.rpow_neg hpi, Real.rpow_mul hpi, Real.rpow_natCast, inv_pow]

/-- Nonnegativity of `feynmanIntegral` for pointwise nonnegative test functions `f`. -/
theorem feynmanIntegral_nonneg (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ} (hf : ∀ k, 0 ≤ f k) :
    0 ≤ feynmanIntegral D M p m ν f := by
  rw [feynmanIntegral_def]
  exact mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
    (MeasureTheory.integral_nonneg fun k ↦ mul_nonneg (hf k) (feynmanIntegrand_nonneg M p m ν k))

/-- `ℝ≥0∞`-valued Lebesgue-integral version of `feynmanIntegral`. -/
noncomputable def feynmanIntegralENNReal (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2))) *
    ∫⁻ k : ι → EuclideanSpace ℝ (Fin D),
      f k * ENNReal.ofReal (feynmanIntegrand M p m ν k) ∂(Measure.pi fun _ ↦ volume)

/-- Unfolding characterization of `feynmanIntegralENNReal`. -/
theorem feynmanIntegralENNReal_def (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞) :
    feynmanIntegralENNReal D M p m ν f =
      ENNReal.ofReal (Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2))) *
        ∫⁻ k : ι → EuclideanSpace ℝ (Fin D),
          f k * ENNReal.ofReal (feynmanIntegrand M p m ν k) ∂(Measure.pi fun _ ↦ volume) := by
  rw [feynmanIntegralENNReal]

/-- The normalization constant `I_G = feynmanIntegral D M p m ν (fun _ ↦ 1)`. -/
noncomputable def feynmanNormConst (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ) : ℝ :=
  feynmanIntegral D M p m ν (fun _ ↦ 1)

/-- Unfolding characterization of `feynmanNormConst`. -/
theorem feynmanNormConst_def (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ) :
    feynmanNormConst D M p m ν = feynmanIntegral D M p m ν (fun _ ↦ 1) := by rw [feynmanNormConst]

/-- The normalized Feynman probability measure `μ_G` on `ι → EuclideanSpace ℝ (Fin D)`. -/
noncomputable def feynmanMeasure (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ) :
    Measure (ι → EuclideanSpace ℝ (Fin D)) :=
  (ENNReal.ofReal (∫ k : ι → EuclideanSpace ℝ (Fin D),
    feynmanIntegrand M p m ν k ∂(Measure.pi fun _ ↦ volume)))⁻¹ •
    (Measure.pi fun _ ↦ volume).withDensity (fun k ↦ ENNReal.ofReal (feynmanIntegrand M p m ν k))

/-- Unfolding characterization of `feynmanMeasure`. -/
theorem feynmanMeasure_def (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ) :
    feynmanMeasure D M p m ν = (ENNReal.ofReal (∫ k : ι → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand M p m ν k ∂(Measure.pi fun _ ↦ volume)))⁻¹ •
      (Measure.pi fun _ ↦ volume).withDensity
        (fun k ↦ ENNReal.ofReal (feynmanIntegrand M p m ν k)) := by rw [feynmanMeasure]

/-- When the integrand is integrable with positive integral, `feynmanMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_feynmanMeasure (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (hg_int : Integrable (feynmanIntegrand M p m ν) (Measure.pi fun _ ↦ volume))
    (hpos : 0 < ∫ k : ι → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand M p m ν k ∂(Measure.pi fun _ ↦ volume)) :
    IsProbabilityMeasure (feynmanMeasure D M p m ν) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [feynmanMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))]
      feynmanIntegrand M p m ν := Filter.Eventually.of_forall (feynmanIntegrand_nonneg M p m ν)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hnn]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Expectation under `feynmanMeasure` equals `feynmanIntegral / feynmanNormConst`. -/
theorem integral_feynmanMeasure (D : ℕ) {ι E : Type*} [Fintype ι] [Fintype E]
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (ν : E → ℝ)
    (hnorm : 0 < feynmanNormConst D M p m ν) (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ) :
    ∫ k, f k ∂(feynmanMeasure D M p m ν) =
      feynmanIntegral D M p m ν f / feynmanNormConst D M p m ν := by
  let μ₀ : Measure (ι → EuclideanSpace ℝ (Fin D)) := Measure.pi fun _ ↦ volume
  let c : ℝ := Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2))
  let I : ℝ := ∫ k : ι → EuclideanSpace ℝ (Fin D), feynmanIntegrand M p m ν k ∂μ₀
  have hc_pos : 0 < c := Real.rpow_pos_of_pos Real.pi_pos _
  have hnorm_eq : feynmanNormConst D M p m ν = c * I := by
    rw [feynmanNormConst_def, feynmanIntegral_def]; simp only [one_mul, c, I, μ₀]
  have hI_pos : 0 < I := by rw [hnorm_eq] at hnorm; exact pos_of_mul_pos_right hnorm hc_pos.le
  rw [feynmanMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hI_pos.le]
  have h_dens : ∫ k, f k ∂(μ₀.withDensity fun k ↦ ENNReal.ofReal (feynmanIntegrand M p m ν k)) =
      ∫ k, f k * feynmanIntegrand M p m ν k ∂μ₀ := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_feynmanIntegrand M p m ν).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (feynmanIntegrand_nonneg M p m ν k),
      mul_comm]
  rw [show (Measure.pi fun _ ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))) = μ₀ from rfl,
    h_dens, feynmanIntegral_def, hnorm_eq]
  change I⁻¹ * ∫ k, f k * feynmanIntegrand M p m ν k ∂μ₀ =
    (c * ∫ k, f k * feynmanIntegrand M p m ν k ∂μ₀) / (c * I)
  field_simp [hc_pos.ne', hI_pos.ne']

end FeynmanMeasure

/-! ### 2. Brown's Mass-Momentum Spanning Subgraphs and Scaleless Cographs -/

section MassMomentumSpanning

variable {α β : Type*} {D : ℕ} {G : Graph α β}

/-- Brown's mass-momentum spanning condition: `γ ⊆ E(G)` contains all massive edges and each
connected component of `G.restrict γ` has zero total external momentum. -/
def IsMassMomentumSpanning (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (γ : Set β) : Prop :=
  γ ⊆ E(G) ∧ (∀ e ∈ E(G), m e ≠ 0 → e ∈ γ) ∧
    ∀ C : (G.restrict γ).ConnectedComponent, ∑ᶠ v ∈ V(C.1), P v = 0

/-- Unfolding characterization of `IsMassMomentumSpanning`. -/
theorem isMassMomentumSpanning_def (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D))
    (m : β → ℝ) (γ : Set β) :
    IsMassMomentumSpanning G P m γ ↔ γ ⊆ E(G) ∧ (∀ e ∈ E(G), m e ≠ 0 → e ∈ γ) ∧
      ∀ C : (G.restrict γ).ConnectedComponent, ∑ᶠ v ∈ V(C.1), P v = 0 := Iff.rfl

/-- Characterization of `IsMassMomentumSpanning`. -/
@[simp]
theorem isMassMomentumSpanning_iff (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D))
    (m : β → ℝ) (γ : Set β) :
    IsMassMomentumSpanning G P m γ ↔ γ ⊆ E(G) ∧ (∀ e ∈ E(G), m e ≠ 0 → e ∈ γ) ∧
      ∀ C : (G.restrict γ).ConnectedComponent, ∑ᶠ v ∈ V(C.1), P v = 0 := Iff.rfl

/-- Cograph formulation: `γ ⊆ E(G)` such that `G / γ` has zero masses on surviving edges and
zero total momentum at every contracted vertex. -/
def IsScalelessCograph (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (γ : Set β) : Prop :=
  γ ⊆ E(G) ∧ (∀ e ∈ E(G.contractEdges γ), m e = 0) ∧
    ∀ w ∈ V(G.contractEdges γ), ∑ᶠ v ∈ {v ∈ V(G) | G.contractProj γ v = w}, P v = 0

/-- Unfolding characterization of `IsScalelessCograph`. -/
theorem isScalelessCograph_def (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (γ : Set β) :
    IsScalelessCograph G P m γ ↔ γ ⊆ E(G) ∧ (∀ e ∈ E(G.contractEdges γ), m e = 0) ∧
      ∀ w ∈ V(G.contractEdges γ), ∑ᶠ v ∈ {v ∈ V(G) | G.contractProj γ v = w}, P v = 0 := Iff.rfl

/-- Characterization of `IsScalelessCograph`. -/
@[simp]
theorem isScalelessCograph_iff (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (γ : Set β) :
    IsScalelessCograph G P m γ ↔ γ ⊆ E(G) ∧ (∀ e ∈ E(G.contractEdges γ), m e = 0) ∧
      ∀ w ∈ V(G.contractEdges γ), ∑ᶠ v ∈ {v ∈ V(G) | G.contractProj γ v = w}, P v = 0 := Iff.rfl

private lemma vertexSet_component_eq_contractProj_fiber (G : Graph α β) (γ : Set β)
    {v₀ : α} (hv₀ : v₀ ∈ V(G)) :
    V(((G.restrict γ).connectedComponentOf v₀ (by simpa using hv₀)).1) =
      {v ∈ V(G) | G.contractProj γ v = G.contractProj γ v₀} := by
  ext v
  rw [(G.restrict γ).mem_vertexSet_connectedComponentOf_iff (by simpa using hv₀),
    Set.mem_ofPred_eq, eq_comm, G.contractProj_eq_iff_reachable_restrict hv₀]
  exact ⟨fun hr ↦ ⟨by simpa using hr.right_mem, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩

/-- Brown's equivalence: `γ` is mass-momentum spanning iff `G / γ` is completely scaleless. -/
theorem isMassMomentumSpanning_iff_isScalelessCograph (G : Graph α β)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (γ : Set β) :
    IsMassMomentumSpanning G P m γ ↔ IsScalelessCograph G P m γ := by
  rw [isMassMomentumSpanning_iff, isScalelessCograph_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmass : (∀ e ∈ E(G), m e ≠ 0 → e ∈ γ) ↔ ∀ e ∈ E(G.contractEdges γ), m e = 0 := by
    rw [G.edgeSet_contractEdges]
    exact ⟨fun h e ⟨heG, heγ⟩ ↦ by_contra fun hm ↦ heγ (h e heG hm),
      fun h e heG hm ↦ by_contra fun heγ ↦ hm (h e ⟨heG, heγ⟩)⟩
  refine and_congr hmass ⟨fun hcomp w hw ↦ ?_, fun hvert C ↦ ?_⟩
  · rw [G.vertexSet_contractEdges] at hw; obtain ⟨v₀, hv₀, rfl⟩ := hw
    rw [← vertexSet_component_eq_contractProj_fiber G γ hv₀]; exact hcomp _
  · obtain ⟨v₀, hv₀C⟩ := C.property.nonempty
    have hv₀ : v₀ ∈ V(G) := by simpa using C.property.le.vertexSet_mono hv₀C
    rw [C.eq_connectedComponentOf hv₀C, vertexSet_component_eq_contractProj_fiber G γ hv₀]
    exact hvert _ (by rw [G.vertexSet_contractEdges]; exact ⟨v₀, hv₀, rfl⟩)

/-- Monotonicity of mass-momentum spanning subgraphs on graphs with finitely many vertices. -/
theorem IsMassMomentumSpanning.mono [Finite V(G)] {P : α → EuclideanSpace ℝ (Fin D)}
    {m : β → ℝ} {γ₁ γ₂ : Set β} (h₁ : IsMassMomentumSpanning G P m γ₁) (h₁₂ : γ₁ ⊆ γ₂)
    (h₂E : γ₂ ⊆ E(G)) : IsMassMomentumSpanning G P m γ₂ := by
  classical
  refine ⟨h₂E, fun e heG hm ↦ h₁₂ (h₁.2.1 e heG hm), fun C ↦ ?_⟩
  let H₁ := G.restrict γ₁; let H₂ := G.restrict γ₂
  have hle : H₁ ≤ H₂ := G.restrict_mono_right h₁₂
  have _ : Finite V(H₁) := by simpa [H₁] using ‹Finite V(G)›
  have _ : Finite H₁.ConnectedComponent := inferInstance
  let S : Set H₁.ConnectedComponent :=
    {K : H₁.ConnectedComponent | Graph.ConnectedComponent.mapOfLE hle K = C}
  have h_disj : S.PairwiseDisjoint (fun K : H₁.ConnectedComponent ↦ V(K.1)) :=
    fun K₁ _ K₂ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne (Graph.ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂)
  have hV_eq : V(C.1) = ⋃ K ∈ S, V(K.1) := by
    ext v; refine ⟨fun hvC ↦ ?_, fun hvU ↦ ?_⟩
    · have hvH₁ : v ∈ V(H₁) := by simpa [H₁, H₂] using C.property.le.vertexSet_mono hvC
      refine Set.mem_biUnion ?_ (H₁.mem_vertexSet_connectedComponentOf_self hvH₁)
      change Graph.ConnectedComponent.mapOfLE hle (H₁.connectedComponentOf v hvH₁) = C
      rw [Graph.ConnectedComponent.mapOfLE_connectedComponentOf hle hvH₁,
        ← C.eq_connectedComponentOf hvC]
    · obtain ⟨K, hKS, hvK⟩ := Set.mem_iUnion₂.mp hvU
      exact (Graph.ConnectedComponent.mapOfLE_eq_iff hle).mp hKS hvK
  have hK_fin : ∀ K ∈ S, V(K.1).Finite := fun K _ ↦
    (Set.toFinite V(G)).subset (by simpa [H₁] using K.property.le.vertexSet_mono)
  rw [hV_eq, finsum_mem_biUnion h_disj (Set.toFinite S) hK_fin]
  exact finsum_mem_eq_zero_of_forall_eq_zero fun K _ ↦ h₁.2.2 K

/-- On a connected graph with total conserved momentum, `E(G)` is mass-momentum spanning. -/
theorem isMassMomentumSpanning_edgeSet (hG : G.Connected)
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) (m : β → ℝ) :
    IsMassMomentumSpanning G P m E(G) := by
  refine ⟨Subset.rfl, fun _ he _ ↦ he, fun C ↦ ?_⟩
  have hres : G.restrict E(G) = G := G.restrict_self
  obtain ⟨v₀, hv₀C⟩ := C.property.nonempty
  have hv₀G : v₀ ∈ V(G) := by simpa [hres] using C.property.le.vertexSet_mono hv₀C
  have hCprop : C.1.IsConnectedComponentOf G := by simpa [hres] using C.property
  rw [hCprop.eq_of_mem_of_mem
    (Graph.connected_iff_isConnectedComponentOf_self.mp hG) hv₀C hv₀G, hP]

/-- Indicator `δ_γ^{m.m.} ∈ {0, 1}` for whether `γ` is mass-momentum spanning in `G`. -/
noncomputable def deltaMM {α β : Type*} {D : ℕ} (G : Graph α β)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (γ : Set β) : ℝ :=
  @ite ℝ (IsMassMomentumSpanning G P m γ) (Classical.propDecidable _) 1 0

/-- Unfolding characterization of `deltaMM`. -/
theorem deltaMM_def (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (γ : Set β) :
    deltaMM G P m γ =
      @ite ℝ (IsMassMomentumSpanning G P m γ) (Classical.propDecidable _) 1 0 := by rw [deltaMM]

/-- `deltaMM G P m γ = 1` if and only if `γ` is mass-momentum spanning. -/
theorem deltaMM_eq_one_iff (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (γ : Set β) : deltaMM G P m γ = 1 ↔ IsMassMomentumSpanning G P m γ := by
  rw [deltaMM_def]; split_ifs with h <;> simp only [h, zero_ne_one]

/-- `deltaMM G P m γ = 0` if and only if `γ` is not mass-momentum spanning. -/
theorem deltaMM_eq_zero_iff (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (γ : Set β) : deltaMM G P m γ = 0 ↔ ¬ IsMassMomentumSpanning G P m γ := by
  rw [deltaMM_def]
  split_ifs with h <;> simp only [h, one_ne_zero, not_true_eq_false, not_false_eq_true]

/-- `deltaMM` is nonnegative. -/
theorem deltaMM_nonneg (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (γ : Set β) : 0 ≤ deltaMM G P m γ := by rw [deltaMM_def]; split_ifs <;> norm_num

/-- `deltaMM` is at most `1`. -/
theorem deltaMM_le_one (G : Graph α β) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (γ : Set β) : deltaMM G P m γ ≤ 1 := by rw [deltaMM_def]; split_ifs <;> norm_num

/-- Monotonicity of `deltaMM` along `γ₁ ⊆ γ₂ ⊆ E(G)` when `V(G)` is finite. -/
theorem deltaMM_mono [Finite V(G)] (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    {γ₁ γ₂ : Set β} (h₁₂ : γ₁ ⊆ γ₂) (h₂E : γ₂ ⊆ E(G)) :
    deltaMM G P m γ₁ ≤ deltaMM G P m γ₂ := by
  by_cases h₁ : IsMassMomentumSpanning G P m γ₁
  · rw [(deltaMM_eq_one_iff G P m γ₁).mpr h₁,
      (deltaMM_eq_one_iff G P m γ₂).mpr (h₁.mono h₁₂ h₂E)]
  · rw [(deltaMM_eq_zero_iff G P m γ₁).mpr h₁]; exact deltaMM_nonneg G P m γ₂

end MassMomentumSpanning

/-! ### 3. Loop Number, Generalized Degree of Divergence, and Erratum 1 -/

section DegreeOfDivergence

variable {α β : Type*} {G : Graph α β}

/-- Loop count `L_γ` of a subgraph `γ`, defined as `(G.restrict γ).cyclomaticNumber`. -/
noncomputable def loopCount (G : Graph α β) (γ : Set β) : ℕ := (G.restrict γ).cyclomaticNumber

/-- Unfolding characterization of `loopCount`. -/
theorem loopCount_def (G : Graph α β) (γ : Set β) :
    loopCount G γ = (G.restrict γ).cyclomaticNumber := by rw [loopCount]

/-- The empty edge subset has loop count `0`. -/
@[simp]
theorem loopCount_empty (G : Graph α β) : loopCount G ∅ = 0 := by
  rw [loopCount_def, Graph.cyclomaticNumber_def]
  have hres : G.restrict ∅ = Graph.noEdge V(G) β := by ext <;> simp
  rw [hres, Graph.edgeSet_noEdge, Graph.vertexSet_noEdge, Graph.componentCount_noEdge,
    Set.ncard_empty, zero_add, Nat.sub_self]

/-- The full edge set `E(G)` has loop count equal to `G.cyclomaticNumber`. -/
theorem loopCount_edgeSet (G : Graph α β) : loopCount G E(G) = G.cyclomaticNumber := by
  rw [loopCount_def, G.restrict_self]

private lemma restrict_sdiff_singleton_eq_deleteEdges (G : Graph α β) (γ : Set β) (e : β) :
    G.restrict (γ \ {e}) = (G.restrict γ).deleteEdges {e} := by
  refine Graph.ext (by simp) fun f x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.deleteEdges_isLink, mem_sdiff, mem_singleton_iff]; tauto

/-- Deleting one edge leaves `loopCount` unchanged or drops it by `1`. -/
theorem loopCount_sdiff_singleton_eq_or [Finite V(G)] [Finite E(G)] (γ : Set β) (e : β) :
    loopCount G (γ \ {e}) = loopCount G γ ∨ loopCount G (γ \ {e}) + 1 = loopCount G γ := by
  let H := G.restrict γ
  have _ : Finite V(H) := by simpa [H] using ‹Finite V(G)›
  have _ : Finite E(H) := ((Set.toFinite E(G)).subset (by simp [H])).to_subtype
  by_cases heH : e ∈ E(H)
  · by_cases hb : H.IsBridge e
    · left; rw [loopCount_def, loopCount_def, restrict_sdiff_singleton_eq_deleteEdges]
      exact hb.cyclomaticNumber_deleteEdges
    · right; rw [loopCount_def, loopCount_def, restrict_sdiff_singleton_eq_deleteEdges]
      exact H.cyclomaticNumber_deleteEdges_add_one_of_not_isBridge heH hb
  · left; rw [loopCount_def, loopCount_def, ← G.restrict_edgeSet_inter (γ \ {e}),
      ← G.restrict_edgeSet_inter γ]
    have heq : E(G) ∩ (γ \ {e}) = E(G) ∩ γ := by
      ext f; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
      refine ⟨fun ⟨hfG, hfγ, _⟩ ↦ ⟨hfG, hfγ⟩, fun ⟨hfG, hfγ⟩ ↦ ⟨hfG, hfγ, ?_⟩⟩
      rintro rfl; exact heH (by simpa [H] using ⟨hfG, hfγ⟩)
    rw [heq]

/-- Removing one edge reduces `loopCount` by at most `1`. -/
theorem loopCount_sdiff_singleton_le [Finite V(G)] [Finite E(G)] (γ : Set β) (e : β) :
    loopCount G γ - loopCount G (γ \ {e}) ≤ 1 := by
  rcases loopCount_sdiff_singleton_eq_or (G := G) γ e with h | h <;> omega

/-- Monotonicity of `loopCount` under `γ₁ ⊆ γ₂` on finite graphs. -/
theorem loopCount_mono [Finite V(G)] [Finite E(G)] {γ₁ γ₂ : Set β} (h : γ₁ ⊆ γ₂) :
    loopCount G γ₁ ≤ loopCount G γ₂ := by
  have hstep : ∀ F : Set β, F.Finite → ∀ γ₀ : Set β, loopCount G γ₀ ≤ loopCount G (γ₀ ∪ F) := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty => intro γ₀; rw [union_empty]
    | @insert a F _ _ ih =>
      intro γ₀; by_cases ha0 : a ∈ γ₀
      · rw [show γ₀ ∪ insert a F = γ₀ ∪ F by
          ext x; by_cases hx : x = a <;> simp [hx, ha0]]
        exact ih γ₀
      · have hsdiff : (γ₀ ∪ insert a F) \ {a} = γ₀ ∪ F := by
          ext x; by_cases hx : x = a <;> simp [hx, ha0, ‹a ∉ F›]
        have hle : loopCount G ((γ₀ ∪ insert a F) \ {a}) ≤ loopCount G (γ₀ ∪ insert a F) := by
          rcases loopCount_sdiff_singleton_eq_or (G := G) (γ₀ ∪ insert a F) a with h | h <;> omega
        rw [hsdiff] at hle; exact (ih γ₀).trans hle
  have hfin : ((E(G) ∩ γ₂) \ (E(G) ∩ γ₁)).Finite :=
    (Set.toFinite E(G)).subset (sdiff_subset.trans inter_subset_left)
  have hmain := hstep _ hfin (E(G) ∩ γ₁)
  rw [Set.union_sdiff_cancel (inter_subset_inter_right E(G) h)] at hmain
  simpa only [loopCount_def, G.restrict_edgeSet_inter] using hmain

/-- The superficial degree of divergence `ω₀ = ∑_{e ∈ E(G)} ν_e - D L_G / 2`. -/
noncomputable def superficialDeg (G : Graph α β) (D : ℕ) (ν : β → ℝ) : ℝ :=
  (∑ᶠ e ∈ E(G), ν e) - (D : ℝ) * (G.cyclomaticNumber : ℝ) / 2

/-- Unfolding characterization of `superficialDeg`. -/
theorem superficialDeg_def (G : Graph α β) (D : ℕ) (ν : β → ℝ) :
    superficialDeg G D ν = (∑ᶠ e ∈ E(G), ν e) - (D : ℝ) * (G.cyclomaticNumber : ℝ) / 2 := by
  rw [superficialDeg]

/-- Generalized degree of divergence `ω(γ)` (`feynsamp.tex:128-130`), with `ω(∅) = 1`. -/
noncomputable def genDeg (G : Graph α β) (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (γ : Set β) : ℝ :=
  @ite ℝ (γ = ∅) (Classical.propDecidable _) 1
    ((∑ᶠ e ∈ γ ∩ E(G), ν e) - (D : ℝ) * (loopCount G γ : ℝ) / 2 -
      superficialDeg G D ν * deltaMM G P m γ)

/-- Unfolding characterization of `genDeg`. -/
theorem genDeg_def (G : Graph α β) (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (γ : Set β) :
    genDeg G D ν P m γ = @ite ℝ (γ = ∅) (Classical.propDecidable _) 1
      ((∑ᶠ e ∈ γ ∩ E(G), ν e) - (D : ℝ) * (loopCount G γ : ℝ) / 2 -
        superficialDeg G D ν * deltaMM G P m γ) := by rw [genDeg]

/-- Base value `ω(∅) = 1`. -/
@[simp]
theorem genDeg_empty (G : Graph α β) (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) : genDeg G D ν P m ∅ = 1 := by
  rw [genDeg_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Formula for `genDeg` on a nonempty edge subset `γ`. -/
theorem genDeg_of_nonempty (G : Graph α β) (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {γ : Set β} (hγ : γ.Nonempty) :
    genDeg G D ν P m γ = (∑ᶠ e ∈ γ ∩ E(G), ν e) - (D : ℝ) * (loopCount G γ : ℝ) / 2 -
      superficialDeg G D ν * deltaMM G P m γ := by
  rw [genDeg_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hγ.ne_empty

/-- On a connected graph with conserved external momenta and nonempty edge set, `ω(E(G)) = 0`. -/
theorem genDeg_edgeSet (G : Graph α β) (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (hG : G.Connected) (hE : E(G).Nonempty) (hP : ∑ᶠ v ∈ V(G), P v = 0) :
    genDeg G D ν P m E(G) = 0 := by
  rw [genDeg_of_nonempty G D ν P m hE, inter_self, loopCount_edgeSet,
    (deltaMM_eq_one_iff G P m E(G)).mpr (isMassMomentumSpanning_edgeSet hG hP m), mul_one,
    ← superficialDeg_def, sub_self]

/-- Single-edge deletion difference for `genDeg` when `e ∈ γ ∩ E(G)` and `(γ \ {e}).Nonempty`. -/
theorem genDeg_sub_sdiff_singleton [Finite E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {γ : Set β} {e : β}
    (he : e ∈ γ ∩ E(G)) (hne : (γ \ {e}).Nonempty) :
    genDeg G D ν P m γ - genDeg G D ν P m (γ \ {e}) =
      ν e - (D : ℝ) * ((loopCount G γ : ℝ) - (loopCount G (γ \ {e}) : ℝ)) / 2 -
        superficialDeg G D ν * (deltaMM G P m γ - deltaMM G P m (γ \ {e})) := by
  rw [genDeg_of_nonempty G D ν P m ⟨e, he.1⟩, genDeg_of_nonempty G D ν P m hne]
  have hfin : ((γ \ {e}) ∩ E(G)).Finite := (Set.toFinite E(G)).subset inter_subset_right
  have he_not : e ∉ (γ \ {e}) ∩ E(G) := fun h ↦ h.1.2 rfl
  have hins : insert e ((γ \ {e}) ∩ E(G)) = γ ∩ E(G) := by
    ext f; by_cases hfe : f = e <;> simp [hfe, he]
  rw [← hins, finsum_mem_insert ν he_not hfin]; ring

/-- Literal `ω₀` expression printed at `feynsamp.tex:129` (`∑_{e ∈ γ} ν_e - D L_G / 2`). -/
noncomputable def literalSourceOmega0 (G : Graph α β) (D : ℕ) (ν : β → ℝ) (γ : Set β) : ℝ :=
  (∑ᶠ e ∈ γ ∩ E(G), ν e) - (D : ℝ) * (G.cyclomaticNumber : ℝ) / 2

/-- Unfolding characterization of `literalSourceOmega0`. -/
theorem literalSourceOmega0_def (G : Graph α β) (D : ℕ) (ν : β → ℝ) (γ : Set β) :
    literalSourceOmega0 G D ν γ =
      (∑ᶠ e ∈ γ ∩ E(G), ν e) - (D : ℝ) * (G.cyclomaticNumber : ℝ) / 2 := by
  rw [literalSourceOmega0]

/-- Erratum 1 (`feynsamp.tex:129`): on the 2-edge banana graph (`D = 2`, `ν ≡ 1`),
`superficialDeg` is `1` while `literalSourceOmega0` varies with `γ` and gives `0` on `{false}`. -/
theorem exists_literalSourceOmega0_ne_superficialDeg :
    let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
    let ν : Bool → ℝ := fun _ ↦ 1
    superficialDeg G 2 ν = 1 ∧ literalSourceOmega0 G 2 ν {false} = 0 ∧
      literalSourceOmega0 G 2 ν Set.univ = 1 ∧
      literalSourceOmega0 G 2 ν {false} ≠ superficialDeg G 2 ν := by
  intro G ν
  have hV : V(G) = {(0 : Fin 2), 1} := by ext x; simp [G]
  have hE : E(G) = Set.univ := by ext b; simp [G]
  have hc : G.componentCount = 1 := Graph.componentCount_banana (Set.univ_nonempty (α := Bool))
  have hcyc : G.cyclomaticNumber = 1 := by
    rw [Graph.cyclomaticNumber_def, hV, hE, hc, Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hsumE : ∑ᶠ e ∈ E(G), ν e = 2 := by
    rw [hE, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]; simp [ν]
  have hsumF : ∑ᶠ e ∈ ({false} : Set Bool) ∩ E(G), ν e = 1 := by
    rw [hE, inter_univ, finsum_mem_singleton]
  have hω₀ : superficialDeg G 2 ν = 1 := by rw [superficialDeg_def, hsumE, hcyc]; norm_num
  have hlitF : literalSourceOmega0 G 2 ν {false} = 0 := by
    rw [literalSourceOmega0_def, hsumF, hcyc]; norm_num
  have hlitU : literalSourceOmega0 G 2 ν Set.univ = 1 := by
    rw [literalSourceOmega0_def, univ_inter, hsumE, hcyc]; norm_num
  exact ⟨hω₀, hlitF, hlitU, by rw [hlitF, hω₀]; norm_num⟩

end DegreeOfDivergence

/-! ### 4. Recursive Hepp Bound `J(γ)`, Prefactor `Z_G`, and Complexity Counts -/

section HeppAndPrefactor

variable {α β : Type*} {G : Graph α β}

/-- Recursive Hepp-like bound `J(γ)` (`feynsamp.tex:131-132`) on `Finset E(G)`. -/
noncomputable def heppBoundFinset (G : Graph α β) (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (γ : Finset E(G)) : ℝ :=
  if γ.card = 0 then 1
  else ∑ e ∈ γ.attach,
    heppBoundFinset G D ν P m (@Finset.erase _ (Classical.typeDecidableEq E(G)) γ e.1) /
      genDeg G D ν P m (Subtype.val ''
        ((@Finset.erase _ (Classical.typeDecidableEq E(G)) γ e.1 : Finset E(G)) : Set E(G)))
termination_by γ.card
decreasing_by
  let _ := Classical.typeDecidableEq E(G)
  exact Finset.card_erase_lt_of_mem e.2

/-- Base case `J(∅) = 1`. -/
@[simp]
theorem heppBoundFinset_empty (G : Graph α β) (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) :
    heppBoundFinset G D ν P m ∅ = 1 := by
  rw [heppBoundFinset]; exact ite_eq_left_iff.mpr fun h ↦ absurd Finset.card_empty h

/-- Recursive expansion of `heppBoundFinset` on a nonempty edge finset `γ`. -/
theorem heppBoundFinset_eq_sum [DecidableEq E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {γ : Finset E(G)} (hγ : γ.Nonempty) :
    heppBoundFinset G D ν P m γ =
      ∑ e ∈ γ, heppBoundFinset G D ν P m (γ.erase e) /
        genDeg G D ν P m (Subtype.val '' ((γ.erase e : Finset E(G)) : Set E(G))) := by
  rw [heppBoundFinset, ite_eq_right_iff.mpr fun h ↦ absurd h hγ.card_pos.ne',
    ← Finset.sum_attach γ (fun e ↦ heppBoundFinset G D ν P m (γ.erase e) /
      genDeg G D ν P m (Subtype.val '' ((γ.erase e : Finset E(G)) : Set E(G))))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [show Classical.typeDecidableEq E(G) = ‹DecidableEq E(G)› from Subsingleton.elim _ _]

/-- Strict positivity of `heppBoundFinset` when every nonempty `δ ⊂ γ` has `ω(δ) > 0`. -/
theorem heppBoundFinset_pos (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D))
    (m : β → ℝ) (γ : Finset E(G))
    (hω : ∀ δ : Finset E(G), δ.Nonempty → δ ⊂ γ →
      0 < genDeg G D ν P m (Subtype.val '' (δ : Set E(G)))) :
    0 < heppBoundFinset G D ν P m γ := by
  classical
  induction hcard : γ.card using Nat.strong_induction_on generalizing γ with
  | ind n ih =>
    rcases γ.eq_empty_or_nonempty with rfl | hne
    · rw [heppBoundFinset_empty]; exact one_pos
    · rw [heppBoundFinset_eq_sum D ν P m hne]
      refine Finset.sum_pos (fun e he ↦ ?_) hne
      have hss : γ.erase e ⊂ γ := Finset.erase_ssubset he
      have hlt : (γ.erase e).card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem he
      have hnum : 0 < heppBoundFinset G D ν P m (γ.erase e) :=
        ih (γ.erase e).card hlt (γ.erase e)
          (fun δ hδne hδss ↦ hω δ hδne (hδss.trans hss)) rfl
      have hden : 0 < genDeg G D ν P m (Subtype.val '' ((γ.erase e : Finset E(G)) : Set E(G))) :=
        by rcases (γ.erase e).eq_empty_or_nonempty with hem | hδne
           · rw [hem, Finset.coe_empty, Set.image_empty, genDeg_empty]; exact one_pos
           · exact hω (γ.erase e) hδne hss
      exact div_pos hnum hden

/-- The terminal Hepp-like bound `J(G) = heppBoundFinset ... Finset.univ`. -/
noncomputable def heppBound (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) : ℝ :=
  heppBoundFinset G D ν P m Finset.univ

/-- Unfolding characterization of `heppBound`. -/
theorem heppBound_def (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) :
    heppBound G D ν P m = heppBoundFinset G D ν P m Finset.univ := by rw [heppBound]

/-- Strict positivity of `heppBound G D ν P m` when every nonempty proper subgraph has
`ω(γ) > 0`. -/
theorem heppBound_pos (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    0 < heppBound G D ν P m := by
  rw [heppBound_def]
  exact heppBoundFinset_pos D ν P m Finset.univ fun δ hδne hδss ↦
    hω δ hδne (Finset.ssubset_univ_iff.mp hδss)

/-- The tropical sampling prefactor `Z_G = J(G) * Γ(ω₀) / ∏_{e ∈ E(G)} Γ(ν_e)`. -/
noncomputable def feynmanPrefactor (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) : ℝ :=
  heppBound G D ν P m * Real.Gamma (superficialDeg G D ν) / ∏ e : E(G), Real.Gamma (ν e.1)

/-- Unfolding characterization of `feynmanPrefactor`. -/
theorem feynmanPrefactor_def (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) :
    feynmanPrefactor G D ν P m = heppBound G D ν P m * Real.Gamma (superficialDeg G D ν) /
      ∏ e : E(G), Real.Gamma (ν e.1) := by rw [feynmanPrefactor]

/-- Strict positivity of `Z_G` when `ω₀ > 0`, `ν_e > 0`, and every proper `ω(γ) > 0`. -/
theorem feynmanPrefactor_pos (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (hω₀ : 0 < superficialDeg G D ν) (hν : ∀ e ∈ E(G), 0 < ν e)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    0 < feynmanPrefactor G D ν P m := by
  rw [feynmanPrefactor_def]
  exact div_pos (mul_pos (heppBound_pos G D ν P m hω) (Real.Gamma_pos_of_pos hω₀))
    (Finset.prod_pos fun e _ ↦ Real.Gamma_pos_of_pos (hν e.1 e.2))

/-- Space complexity table size: `G` has `2^E` edge subsets (`feynsamp.tex:123, 139`). -/
theorem card_finset_edgeSet (G : Graph α β) [Fintype E(G)] :
    Fintype.card (Finset E(G)) = 2 ^ Fintype.card E(G) := Fintype.card_finset

/-- Sum of edge counts over all `2^E` subgraphs equals `E * 2^{E - 1}` (`feynsamp.tex:139`). -/
theorem sum_card_finset_edgeSet (G : Graph α β) [Fintype E(G)]
    (hE : 0 < Fintype.card E(G)) :
    ∑ γ : Finset E(G), γ.card = Fintype.card E(G) * 2 ^ (Fintype.card E(G) - 1) := by
  classical
  have hsum : (∑ γ : Finset E(G), γ.card) + ∑ γ : Finset E(G), γᶜ.card =
      Fintype.card (Finset E(G)) * Fintype.card E(G) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [Finset.card_add_card_compl, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcompl : ∑ γ : Finset E(G), γᶜ.card = ∑ γ : Finset E(G), γ.card :=
    Fintype.sum_bijective Compl.compl compl_involutive.bijective _ _ fun _ ↦ rfl
  have hpow : 2 ^ Fintype.card E(G) = 2 * 2 ^ (Fintype.card E(G) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hE]
  rw [hcompl, card_finset_edgeSet, hpow, ← two_mul, mul_assoc, mul_comm (2 ^ _)] at hsum
  exact Nat.mul_left_cancel (by decide : 0 < 2) hsum

end HeppAndPrefactor

end Papers.arxiv_2504_09613
